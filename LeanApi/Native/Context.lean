import LeanApi.Native.Native

/-! # The runtime context of an app with accounts

What every backend's authenticated routes share: the session storage, the cookie
configuration, the session lifetime, the dummy hash that keeps an unknown account's sign-in as
expensive as a wrong password (decision 2), and the KDF admission gate. The SQLite runtime
(`LeanApi.Native.Runtime`) and the PostgreSQL runtime (`LeanApi.Native.Postgres`) both read it.
`dc` is the SQLite connection set of an app served on SQLite (`NativeApp.withService`) and
`none` for one served on PostgreSQL (`NativeApp.withPostgres`), which opens no SQLite handle. -/
namespace LeanApi.Native
open LeanApi LeanDb LeanDb.Model LeanApi.Core

/-- Bounded KDF admission is independent of the database writer. -/
structure KDFGate where
  active : Std.Mutex Nat
  limit : Nat := 2
  /-- Completed KDF runs, when observed (tests compare the work of two requests). -/
  runs : Option (Std.Mutex Nat) := none

def KDFGate.run (gate : KDFGate) (work : IO A) : IO (Contract.CallResult A E) := do
  let admitted ← gate.active.atomically do
    let count ← get
    if count < gate.limit then
      set (count + 1)
      pure true
    else pure false
  if !admitted then return .error (Native.fault "auth.busy" 503)
  try
    let result ← work
    if let some runs := gate.runs then runs.atomically (modify (· + 1))
    return .ok result
  finally gate.active.atomically (modify (· - 1))

structure Context (s Profile : Type) [IsSchema s] [LeanDb.Model.Entity Profile] : Type 1 where
  profile : LeanDb.Native.EntityStorage s Profile
  store : Auth.Storage s Profile profile
  /-- The SQLite connections, when the app is served on SQLite. -/
  dc : Option DbConns := none
  cookies : Auth.CookieConfig
  fresh : IO Env := Env.fresh
  ttl : Nat := 86400
  dummyHash : String
  kdf : KDFGate

/-! ## Authored authentication: KDF hoisting (design D)

An operation whose metadata lists KDF steps (`FlowMetadata.kdf`) or starts a session is
prepared before writer admission. `.hash f` scrypts input field `f`; `.verify f` runs the
flow's read prefix in a snapshot up to its `verifyCredential` (the probe) to learn the profile
and the stored hash, then verifies there, the dummy hash standing in for a missing profile
(decision 2). All KDF work runs under `KDFGate`, never inside the writer. The admitted flow's
requests are answered from the preparation and rechecked against the live credential. -/

/-- Where the read prefix stopped: at a `verifyCredential` (profile key and stored hash), or
before reaching one. -/
inductive Probe where
  | stop
  | verify (profile : Option String) (stored : Option String)

/-- The password a KDF step consumes: input field `field`, parsed as a `Password`. -/
def kdfPassword (fields : Lean.Json) (field : String) : Option Password :=
  match fields.getObjVal? field with
  | .ok (.str raw) => (Ontology.Password.parse raw).toOption
  | _ => none

end LeanApi.Native
