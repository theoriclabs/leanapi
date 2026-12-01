import LeanContract.Operation
import LeanContract.CallFailure
import LeanContract.Http

/-! # Internal: the LeanJS contract bridge's Lean half

Internal: a dependency of the canonical path, not an authoring surface. No LeanAPI module imports
it, but it is not dead code: lean-react compiles these declarations into every LeanJS client
module, and its host adapter (`engine/adapters/leanjs-contract.mjs`) looks them up by name
(`Contract.Browser.jsonObject`, `jsonEntries`, `jsonNumber`, `decodeErrors`, `frameworkError`).
Renaming or removing one breaks generated LeanReact clients, so the names and signatures are
frozen. Applications never call these; they get typed failures from the interpreter. -/

namespace Contract.Browser
/-- Generic JSON ABI helpers. Host adapters never need DTO-specific tree constructors. -/
def jsonObject (fields : Array (String × Lean.Json)) : Lean.Json := .mkObj fields.toList

def jsonEntries : Lean.Json → Option (Array (String × Lean.Json))
  | .obj fields => some fields.toList.toArray
  | _ => none

def jsonNumber (mantissa : Int) (exponent : Nat) : Lean.Json := .num ⟨mantissa, exponent⟩

def decodeErrors (wire : Lean.Json) : Ontology.Validation Ontology.DecodeErrors := do
  let codec ← Http.validationErrorsCodec
  codec.decode wire

/-- Closed framework channels; domain failures are decoded with the operation's exact Error codec.
`kind` is the host `CallFailure.kind` (`Fetch.mjs`); `versionAhead` arrives as the native
`503 storage.version_ahead` (`CallError.versionAhead`). -/
def frameworkError (kind code : String) (expected received : OperationId) : CallError E :=
  match kind with
  | "unauthenticated" => .unauthenticated
  | "forbidden" => .forbidden
  | "transport" => .transport ⟨code, ""⟩
  | "protocol" => .protocol ⟨code, none, ""⟩
  | "decode" => .decode (Ontology.ValidationErrors.single code)
  | "incompatible" => .incompatible ⟨expected, received⟩
  | "cancelled" => .cancelled
  | "versionAhead" => .protocol ⟨versionAheadCode, some versionAheadStatus, ""⟩
  | _ => .protocol ⟨"client.unknown_failure", none, ""⟩

/-- The bridge agrees with the portable `CallFailure` on every host kind it knows. -/
theorem frameworkError_ofHost? {kind code : String} {expected received : OperationId} {failure : CallFailure}
    (h : CallFailure.ofHost? kind code expected received = some failure) :
    frameworkError (E := E) kind code expected received = failure.toCallError := by
  unfold CallFailure.ofHost? at h
  unfold frameworkError
  split at h <;> (try simp at h) <;> (try subst h) <;> rfl
end Contract.Browser
