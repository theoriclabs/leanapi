import LeanContract.Operation

namespace Contract

/-- The stable code of a read that met stored data newer than the server's code: a `Versioned`
row with a tag this binary does not know yet (for example after a rollback). LeanAPI answers it
with HTTP `503`: the call may succeed once the newer server is back. It is never `500
storage.corrupt` (a server or data bug) and never a domain error. -/
def versionAheadCode : String := "storage.version_ahead"

/-- The HTTP status of `versionAheadCode`. -/
def versionAheadStatus : Nat := 503

/-- The stable code of a cancelled call, from a client abort or a server that saw the client go. -/
def cancelledCode : String := "request.cancelled"

/-- Transport-level failure of a remote call, mirroring the host `CallFailure` class in `Fetch.mjs`
(`kind` → constructor, `code` → payload). Portable data with no IO: components match on it instead of on
strings. Domain errors are not here; they stay in the operation's `Except`. -/
inductive CallFailure where
  | unauthenticated
  | forbidden
  | incompatible (expected received : OperationId)
  | decode (code : String)
  | protocol (code : String)
  | transport (code : String)
  | cancelled
  /-- `503 storage.version_ahead`: the server's stored data is newer than its code. Retry later
  (after the newer server is back); the request itself was fine. -/
  | versionAhead
  deriving Repr, BEq, DecidableEq

namespace CallFailure

/-- The host `kind` string. -/
def kind : CallFailure → String
  | .unauthenticated => "unauthenticated"
  | .forbidden => "forbidden"
  | .incompatible .. => "incompatible"
  | .decode _ => "decode"
  | .protocol _ => "protocol"
  | .transport _ => "transport"
  | .cancelled => "cancelled"
  | .versionAhead => "versionAhead"

/-- The host `code` string, as `Fetch.mjs` produces it. -/
def code : CallFailure → String
  | .unauthenticated => "auth.required"
  | .forbidden => "auth.forbidden"
  | .incompatible .. => "contract.incompatible"
  | .decode code | .protocol code | .transport code => code
  | .cancelled => cancelledCode
  | .versionAhead => versionAheadCode

/-- The same failure in the richer native `CallError`, for code shared with a Lean interpreter.
`CallError` has no version-ahead constructor: it travels as the protocol failure
`storage.version_ahead` at `503`, which is exactly what the server answers for it and what
`ofCallError?` reads back. -/
def toCallError : CallFailure → CallError ε
  | .unauthenticated => .unauthenticated
  | .forbidden => .forbidden
  | .incompatible expected received => .incompatible ⟨expected, received⟩
  | .decode code => .decode (Ontology.ValidationErrors.single code)
  | .protocol code => .protocol { code }
  | .transport code => .transport { code }
  | .cancelled => .cancelled
  | .versionAhead => .protocol { code := versionAheadCode, status := some versionAheadStatus }

/-- The channel failure a native `CallError` denotes; `none` for a domain error, which stays a
typed value. Only the exact protocol failure `storage.version_ahead` at `503` is `.versionAhead`,
and `request.cancelled` at `409` (the server saw the client go) is `.cancelled`, as in `Fetch.mjs`. -/
def ofCallError? : CallError ε → Option CallFailure
  | .domain _ => none
  | .unauthenticated => some .unauthenticated
  | .forbidden => some .forbidden
  | .incompatible details => some (.incompatible details.expected details.received)
  | .decode errors => some (.decode errors.first.code)
  | .protocol error =>
    if error.code == versionAheadCode && error.status == some versionAheadStatus then some .versionAhead
    else if error.code == cancelledCode && error.status == some 409 then some .cancelled
    else some (.protocol error.code)
  | .transport error => some (.transport error.code)
  | .cancelled => some .cancelled

/-- The failure a host `CallFailure` (`kind`, `code`) denotes, or `none` for an unknown kind.
`expected`/`received` fill `.incompatible`, whose identities the host carries in `detail`. -/
def ofHost? (kind code : String) (expected received : OperationId) : Option CallFailure :=
  match kind with
  | "unauthenticated" => some .unauthenticated
  | "forbidden" => some .forbidden
  | "incompatible" => some (.incompatible expected received)
  | "decode" => some (.decode code)
  | "protocol" => some (.protocol code)
  | "transport" => some (.transport code)
  | "cancelled" => some .cancelled
  | "versionAhead" => some .versionAhead
  | _ => none

/-- A retry of the same request may succeed without any change on the client side. -/
def retryable : CallFailure → Bool
  | .transport _ | .versionAhead => true
  | _ => false

/-- Every channel failure survives the native `CallError` channel unchanged. -/
theorem ofCallError?_toCallError (failure : CallFailure) :
    ofCallError? (failure.toCallError (ε := ε)) = some failure := by
  cases failure <;> simp [toCallError, ofCallError?, Ontology.ValidationErrors.single, versionAheadCode,
    versionAheadStatus]

/-- The host `kind`/`code` pair names every failure (`incompatible` with its identities). -/
theorem ofHost?_kind_code (failure : CallFailure) (expected received : OperationId)
    (identities : ∀ e r, failure = .incompatible e r → e = expected ∧ r = received) :
    ofHost? failure.kind failure.code expected received = some failure := by
  cases failure with
  | incompatible e r =>
    obtain ⟨rfl, rfl⟩ := identities e r rfl
    rfl
  | _ => rfl

/-- Version-ahead is read only from `503 storage.version_ahead`: never from another status (a
`500` server bug), another code, or a domain error. -/
theorem ofCallError?_versionAhead {error : CallError ε} (h : ofCallError? error = some .versionAhead) :
    ∃ detail, error = .protocol { code := versionAheadCode, status := some versionAheadStatus, detail } := by
  cases error with
  | protocol e =>
    obtain ⟨code, status, detail⟩ := e
    by_cases hv : (code == versionAheadCode && status == some versionAheadStatus) = true
    · simp only [Bool.and_eq_true, beq_iff_eq] at hv
      obtain ⟨rfl, rfl⟩ := hv
      exact ⟨detail, rfl⟩
    · simp only [ofCallError?, hv, Bool.false_eq_true, ite_false] at h
      split at h <;> simp at h
  | _ => simp [ofCallError?] at h

end CallFailure

/-- The native form of `503 storage.version_ahead`, for a runtime that meets a stored `Versioned`
tag it does not know. -/
def CallError.versionAhead : CallError ε :=
  CallFailure.versionAhead.toCallError

/-- Whether a native failure is `503 storage.version_ahead`. -/
def CallError.isVersionAhead (error : CallError ε) : Bool :=
  CallFailure.ofCallError? error == some .versionAhead

end Contract
