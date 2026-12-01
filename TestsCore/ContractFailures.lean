/- LC-1 (THE-289): the shared channel failures of `LeanContract`, server-free (this module imports
   only `LeanContract`). `503 storage.version_ahead` is its own typed failure, apart from `500`
   server bugs and domain errors; cancellation is one failure wherever it comes from; every existing
   failure keeps its host kind and code. The JavaScript side of the same table is checked by
   `scripts/check_contract_codegen.mjs`. -/
import LeanContract.CallFailure
import LeanContract.Envelope
import LeanContract.Browser
open Contract Ontology

namespace ContractFailures

private def anyId : OperationId := ⟨"checks", "op", "1"⟩
private abbrev Native := CallError String

-- Version-ahead: the host kind and code `Fetch.mjs` produces, and its native form.
#guard CallFailure.versionAhead.kind == "versionAhead"
#guard CallFailure.versionAhead.code == "storage.version_ahead"
#guard (CallFailure.versionAhead.toCallError : Native) == .protocol ⟨"storage.version_ahead", some 503, ""⟩
#guard (CallError.versionAhead : Native).isVersionAhead
#guard CallFailure.versionAhead.retryable && (CallFailure.transport "server.unavailable").retryable
#guard !(CallFailure.protocol "server.internal").retryable && !CallFailure.cancelled.retryable

-- Never read from a 500, from another 503 code, from a code without a status, or from a domain error.
#guard !(CallError.protocol ⟨"storage.version_ahead", some 500, ""⟩ : Native).isVersionAhead
#guard !(CallError.protocol ⟨"storage.version_ahead", none, ""⟩ : Native).isVersionAhead
#guard !(CallError.protocol ⟨"storage.corrupt", some 503, ""⟩ : Native).isVersionAhead
#guard !(CallError.transport ⟨"storage.version_ahead", ""⟩ : Native).isVersionAhead
#guard !(CallError.domain "storage.version_ahead" : Native).isVersionAhead
#guard CallFailure.ofCallError? (CallError.domain "unavailable" : Native) == none
#guard CallFailure.ofCallError? (CallError.protocol ⟨"storage.corrupt", some 500, ""⟩ : Native) ==
  some (.protocol "storage.corrupt")

-- A server-reported cancellation (`409 request.cancelled`) is the same failure as a client abort.
#guard CallFailure.ofCallError? (CallError.protocol ⟨"request.cancelled", some 409, ""⟩ : Native) == some .cancelled
#guard CallFailure.ofCallError? (CallError.protocol ⟨"request.cancelled", some 500, ""⟩ : Native) ==
  some (.protocol "request.cancelled")

-- Every existing failure keeps its host kind and code (backward compatibility).
private def existing : List CallFailure :=
  [.unauthenticated, .forbidden, .incompatible anyId anyId, .decode "decode.nat", .protocol "server.internal",
   .transport "server.unavailable", .cancelled]
#guard existing.map CallFailure.kind ==
  ["unauthenticated", "forbidden", "incompatible", "decode", "protocol", "transport", "cancelled"]
#guard existing.map CallFailure.code ==
  ["auth.required", "auth.forbidden", "contract.incompatible", "decode.nat", "server.internal",
   "server.unavailable", "request.cancelled"]
#guard (existing ++ [CallFailure.versionAhead]).all fun failure =>
  CallFailure.ofHost? failure.kind failure.code anyId anyId == some failure &&
  CallFailure.ofCallError? (failure.toCallError : Native) == some failure
#guard CallFailure.ofHost? "bogus" "x" anyId anyId == none

-- Decision-5 framework classes, refined by the `x-leanapp-error` code exactly as `Fetch.mjs` does.
#guard Envelope.errorCodeHeader == "x-leanapp-error"
#guard Envelope.Framework.unavailable.failure (some "storage.version_ahead") == .versionAhead
#guard Envelope.Framework.unavailable.failure == .transport "server.unavailable"
#guard Envelope.Framework.unavailable.failure (some "database.busy") == .transport "server.unavailable"
#guard Envelope.Framework.internal.failure (some "storage.version_ahead") == .protocol "server.internal"
#guard Envelope.Framework.internal.failure (some "storage.corrupt") == .protocol "server.internal"
#guard Envelope.Framework.conflict.failure (some "request.cancelled") == .cancelled
#guard Envelope.Framework.conflict.failure == .protocol "request.conflict"
#guard [Envelope.Framework.unauthorized, .forbidden, .badRequest, .notFound, .tooManyRequests].map (·.failure) ==
  [.unauthenticated, .forbidden, .protocol "request.bad_request", .protocol "operation.not_found",
   .protocol "request.rate_limited"]

-- The LeanJS bridge (`Contract.Browser.frameworkError`) agrees on every host kind.
#guard (Browser.frameworkError "versionAhead" "storage.version_ahead" anyId anyId : Native).isVersionAhead
#guard (Browser.frameworkError "transport" "server.unavailable" anyId anyId : Native) ==
  .transport ⟨"server.unavailable", ""⟩
#guard (Browser.frameworkError "bogus" "x" anyId anyId : Native) == .protocol ⟨"client.unknown_failure", none, ""⟩

/-- A domain error type with one payload-free constructor named like the framework class `unavailable`. -/
private def domainCodec : Codec String where
  schema := .variant [("unavailable", .unit)]
  encode tag := JsonWire.tagged tag .null
  decode value := do
    let tag ← JsonWire.stringField "tag" value
    if tag == "unavailable" then pure tag else Validation.fail "decode.unknown_tag"

private def check (label : String) (condition : Bool) : IO Unit :=
  unless condition do throw (IO.userError ("FAIL: " ++ label))

/-- A decision-5 reply with its header, as a Lean client reads it: decode, then classify. -/
private def classify (status : Nat) (header : Option String) (body : Lean.Json) : Option CallFailure :=
  match Envelope.decodeAny Codec.unit domainCodec status body with
  | .ok (.framework framework) => some (framework.failure header)
  | _ => none

def main : IO Unit := do
  let unavailable := Envelope.frameworkError .unavailable
  check "503 + storage.version_ahead" (classify 503 (some versionAheadCode) unavailable == some .versionAhead)
  check "503 without the header" (classify 503 none unavailable == some (.transport "server.unavailable"))
  check "500 + storage.corrupt" (classify 500 (some "storage.corrupt") (Envelope.frameworkError .internal) ==
    some (.protocol "server.internal"))
  check "409 + request.cancelled" (classify 409 (some cancelledCode) (Envelope.frameworkError .conflict) ==
    some .cancelled)
  -- A domain constructor named like a framework class is a domain error at its own status, and the
  -- framework class at the framework's status: the status, not the name, decides.
  let domain := Envelope.domainError domainCodec "unavailable"
  check "the domain error is the bare constructor" (domain.compress == "{\"error\":\"unavailable\"}")
  match Envelope.decodeAny Codec.unit domainCodec 422 domain with
  | .ok (.domain "unavailable") => pure ()
  | _ => check "a 422 domain error is not a framework failure" false
  check "the same body at 503 is the framework class" (classify 503 (some versionAheadCode) domain == some .versionAhead)
  IO.println "PASS contract failures: versionAhead, cancelled, and every existing failure unchanged"

end ContractFailures
