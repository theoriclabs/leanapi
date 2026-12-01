import LeanApi.Native.Auth
import LeanApi.Native.NativeStorage

namespace LeanApi.Native.Auth
open LeanApi LeanDb LeanDb.Model LeanApi.Core Ontology

/-- The session storage of an app with accounts, generated with the schema
(`native_credential_storage%`). Credentials and sessions are private storage, never
contracts or an extra authentication API: the credential table is the app's own entity
(`credential C.profile C.hash`), written by its own operations. -/
structure Storage (s Profile : Type) [IsSchema s]
    (profile : LeanDb.Native.EntityStorage s Profile) : Type 1 where
  Session : Type
  session : LeanDb.Native.EntityStorage s Session
  sessionMake : Ontology.Ref Profile → String → String → Instant → Nat → Session
  sessionProfile : Session → Ontology.Ref Profile
  sessionExpires : Session → Instant
  sessionRevoked : Session → Bool
  sessionCSRF : Session → String
  sessionVersion : Session → Nat
  sessionLookup : String → Read s (Option Session)
  revoke : {Scope E : Type} → String → Native.CommandM Scope s E Unit
  /-- The session table's model entity: what portable storage requests (`Program`, the
  PostgreSQL runtime) carry for it. -/
  sessionEntity : LeanDb.Model.Entity Session
  /-- The session with this token digest, as a portable storage program: one lookup on the
  session table's digest column (unique, so indexed). PostgreSQL runs it. -/
  sessionFind : {Scope : Type} → {access : LeanDb.Model.Access} → String →
    LeanDb.Model.Program (LeanDb.Native.storageResources s) access Scope
      (Option (LeanDb.Model.Row Scope Session))
  /-- The change that revokes a session (`revoked := true`). -/
  sessionRevoke : LeanDb.Model.Change Session

class HasStorage (s Profile : Type) [schema : outParam (IsSchema s)]
    (profile : outParam (LeanDb.Native.EntityStorage s Profile)) : Type 1 where
  storage : Storage s Profile profile

private def insertPrivate {s Scope T E} [IsSchema s]
    (storage : LeanDb.Native.EntityStorage s T) (value : T) : Native.CommandM Scope s E Unit :=
  letI := storage.entity
  letI := storage.unique
  letI := storage.foreignKey
  letI := storage.schema
  do
    let checked ← (LeanDb.Entity.check T value).orAbort
      (fun _ => Native.fault "auth.invalid_storage")
    discard <| (Txn.insert T checked).orAbort fun
      | .duplicate _ _ => Native.fault "auth.storage_duplicate"
      | .missingRef _ => Native.fault "auth.storage_missing_reference"

/-- The live session with this token digest: its row, expiry, revocation, CSRF digest and the
live profile it names. -/
def Storage.live {s Profile Scope} [IsSchema s] [LeanDb.Model.Entity Profile]
    {profile : LeanDb.Native.EntityStorage s Profile} (store : Storage s Profile profile)
    (digest : String) : Read s (Option (LiveSession Scope Profile)) := do
  let some session ← store.sessionLookup digest | return none
  let reference := store.sessionProfile session
  match profile.find reference with
  | .error _ => return none
  | .ok program =>
    let live ← program
    return some { profile := live
                  expiresAt := store.sessionExpires session
                  enabled := true
                  revoked := store.sessionRevoked session
                  csrfDigest := store.sessionCSRF session }

/-! ## Authored authentication (DDD-LAPI-06, design D)

The KDF steps an operation reaches (`FlowMetadata.kdf`) are prepared before writer admission,
under `KDFGate`; the admitted flow's `hashPassword`/`verifyCredential` requests are answered
from this preparation, and `startSession` inserts the session row prepared here. -/

/-- One prepared `verifyCredential`: the profile it looked up (or none), the stored hash it
verified against (or the dummy), and the verdict. -/
structure Verified where
  private mk ::
  profile : Option String
  private password : String
  stored : Option String
  accepted : Bool

/-- Native preparation of an authored operation. No `Repr`/`Wire`: it holds a raw token. -/
structure Preparation where
  private mk ::
  private hashes : List (String × String)
  verifications : List Verified
  session : Prepared

def Preparation.create (hashes : List (Password × String)) (verifications : List Verified)
    (session : Prepared) : Preparation :=
  ⟨hashes.map (fun (password, hash) => (password.value, hash)), verifications, session⟩

/-- Verify `password` against `stored` (or the dummy hash): the same scrypt work either way. -/
def verifyPrepared (profile : Option String) (password : Password) (stored : Option String)
    (dummyHash : String) : IO Verified := do
  let accepted ← checkPassword password stored dummyHash
  pure ⟨profile, password.value, stored, accepted⟩

/-- Constant-time equality of two optional secrets (`LeanApi.secureEq`, AU-4): both present
and equal, or both absent. `secureEq` compares SHA-256 digests, so neither the position of the
first difference nor the length of either side leaks; an absent side is compared against the
empty string so the work does not depend on which side is missing. -/
def secureEqOption (a b : Option String) : Bool :=
  let same := LeanApi.secureEq (a.getD "") (b.getD "")
  a.isSome == b.isSome && same

/-- The prepared hash of exactly this password, if the preparation computed one. Every
prepared password is compared (constant time, AU-4); the first match wins. -/
def Preparation.hashOf (preparation : Preparation) (password : Password) : Option String :=
  preparation.hashes.foldl (init := none) fun found (value, hash) =>
    let same := LeanApi.secureEq value password.value
    match found with
    | some hash => some hash
    | none => if same then some hash else none

/-- Accept only the prepared verdict for this profile, this password and this stored hash. A
credential that changed between preparation and admission is refused (`none`). The password
and the stored hash are compared in constant time (`LeanApi.secureEq`, AU-4) for every
prepared verification. -/
def Preparation.verdict (preparation : Preparation) (profile : String) (password : Password)
    (stored : Option String) : Bool :=
  preparation.verifications.foldl (init := false) fun accepted verified =>
    let samePassword := LeanApi.secureEq verified.password password.value
    let sameStored := secureEqOption verified.stored stored
    accepted || (verified.accepted && verified.profile == some profile && sameStored && samePassword)

/-- `Auth.startSession`: the session row, in the operation's own transaction. -/
def Storage.startSession {s Scope Profile E} [IsSchema s]
    {profile : LeanDb.Native.EntityStorage s Profile} (store : Storage s Profile profile)
    (env : Env) (prepared : Prepared) (reference : Ontology.Ref Profile) (ttl : Nat) :
    Native.CommandM Scope s E Unit := do
  let expires ← (Instant.ofEpochSeconds (Int.ofNat (env.now + ttl))).orAbort
    (fun _ => Native.fault "clock.invalid")
  insertPrivate store.session (store.sessionMake reference prepared.tokenDigest prepared.csrfDigest expires 1)

/-- Did this operation start the prepared session? Read inside its own transaction. -/
def Storage.started {s Profile} [IsSchema s] {profile : LeanDb.Native.EntityStorage s Profile}
    (store : Storage s Profile profile) (prepared : Prepared) : Read s Bool := do
  return (← store.sessionLookup prepared.tokenDigest).isSome

/-! ## The same session storage as portable programs (PostgreSQL)

LeanDB's PostgreSQL backend interprets model `Program`s (`LeanDb.Postgres.runQuery` /
`runCommand`), not the SQLite `Read`/`Txn` meaning. These are the session steps above as
storage requests over the same schema evidence (`storageResources s`): the lookup, the live
profile, rotation (revocation) and the session row a sign-up or sign-in starts. They run inside
the operation's own snapshot or transaction, exactly as the SQLite steps do. -/

section Portable
open LeanDb.Model (Program StorageRequest Constraint)

/-- `Storage.live` as a program: the session with this digest and the live profile it names. -/
def Storage.liveProgram {s Profile Scope} {access : LeanDb.Model.Access} [IsSchema s]
    [LeanDb.Model.Entity Profile] {profile : LeanDb.Native.EntityStorage s Profile}
    (store : Storage s Profile profile) (digest : String) :
    Program (LeanDb.Native.storageResources s) access Scope (Option (LiveSession Scope Profile)) := do
  let some row ← store.sessionFind (Scope := Scope) (access := access) digest | return none
  let session := row.value
  let live ← Program.request (StorageRequest.find (resources := LeanDb.Native.storageResources s)
    (Scope := Scope) (access := access) profile (store.sessionProfile session))
  return some { profile := live
                expiresAt := store.sessionExpires session
                enabled := true
                revoked := store.sessionRevoked session
                csrfDigest := store.sessionCSRF session }

/-- `Storage.revoke` as a program: mark the session with this digest revoked (rotation). -/
def Storage.revokeProgram {s Profile Scope} [IsSchema s] {profile : LeanDb.Native.EntityStorage s Profile}
    (store : Storage s Profile profile) (digest : String) :
    Program (LeanDb.Native.storageResources s) .command Scope Unit := do
  let some row ← store.sessionFind (Scope := Scope) (access := .command) digest | return ()
  let revoked ← (letI := store.sessionEntity
    Program.request (StorageRequest.update (resources := LeanDb.Native.storageResources s)
      store.session row store.sessionRevoke ([] : List (Constraint Empty))))
  match revoked with
  | .ok () => return ()
  | .error impossible => nomatch impossible

/-- `Storage.startSession` as a program: the prepared session row, in the operation's own
transaction. A failure is a framework error that aborts the transaction. -/
def Storage.startSessionProgram {s Scope Profile E} [IsSchema s]
    {profile : LeanDb.Native.EntityStorage s Profile} (store : Storage s Profile profile)
    (env : Env) (prepared : Prepared) (reference : Ontology.Ref Profile) (ttl : Nat) :
    Program (LeanDb.Native.storageResources s) .command Scope (Except (Contract.CallError E) Unit) := do
  match Instant.ofEpochSeconds (Int.ofNat (env.now + ttl)) with
  | .error _ => return .error (Native.fault "clock.invalid")
  | .ok expires =>
    let row := store.sessionMake reference prepared.tokenDigest prepared.csrfDigest expires 1
    let inserted ← (letI := store.sessionEntity
      Program.request (StorageRequest.insert (resources := LeanDb.Native.storageResources s)
        (Scope := Scope) store.session row ([] : List (Constraint Empty))))
    match inserted with
    | .ok _ => return .ok ()
    | .error impossible => nomatch impossible

/-- `Storage.started` as a program. -/
def Storage.startedProgram {s Profile Scope} {access : LeanDb.Model.Access} [IsSchema s]
    {profile : LeanDb.Native.EntityStorage s Profile} (store : Storage s Profile profile)
    (prepared : Prepared) : Program (LeanDb.Native.storageResources s) access Scope Bool := do
  return (← store.sessionFind (Scope := Scope) (access := access) prepared.tokenDigest).isSome

end Portable

end LeanApi.Native.Auth
