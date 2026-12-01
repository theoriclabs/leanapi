import LeanApi.Native.Context
import LeanDb.Postgres

/-! # The PostgreSQL runtime

The same witnessed operations the SQLite runtime serves (`LeanApi.Native.Runtime`), run on
PostgreSQL through LeanDB's interpreter of model programs (`LeanDb.Postgres.runQuery` /
`runCommand`). Only the request answers differ; the flow interpreter (`Flow.run`), the input
binding (`inputFromRequest`) and the reply (`resultReplyAt`) are the SQLite runtime's own.

* **Queries** run in one read-only snapshot: the actor is resolved there (session lookup and
  live profile, `Auth.Storage.liveProgram`), then the flow runs against the same snapshot.
* **Commands** run in one transaction: actor resolution (with the Origin/CSRF checks of a
  mutation), the flow, and its revision notifications. A domain error or a framework error
  aborts the transaction (`pool.transaction` with `.abort`), so nothing it wrote, and no
  notification, survives.
* **Authored authentication** (design D): an operation with KDF steps or a session is prepared
  before the transaction, as on SQLite: `.hash f` scrypts under `KDFGate`; `.verify f` runs the
  flow's read prefix in a read-only snapshot up to its `verifyCredential` (the probe) and
  verifies there, the dummy hash standing in for an unknown account (decision 2, the same KDF
  work). In the transaction a presented session is rotated (revoked), the flow's
  `hashPassword`/`verifyCredential`/`startSession` are answered from the preparation (and
  rechecked against the live credential), and the session row is inserted. Cookies and the
  token-mode body leave only after commit.
* **Faults.** A read that meets a `deriving Versioned` value written by a newer binary
  (`DbFault.isVersionAhead`) answers `503 storage.version_ahead` with `Retry-After`
  (`Contract.CallError.versionAhead`, through the shared `faultError`), never
  `500 storage.corrupt` (DDD v2 golden spec, section 2.2), exactly as on SQLite.
* **External work** (`External.run`) runs in three phases on these algebras
  (`LeanApi.Native.External`): the flow's reads in one read-only snapshot, the call outside any
  transaction, then the rest in one transaction. Inside a transaction the call is refused
  (`op.write_before_external`). -/
namespace LeanApi.Native
open LeanApi LeanApi.Core LeanDb LeanDb.Model

/-! ## Faults -/

/-- `503 storage.version_ahead` (`Contract.CallError.versionAhead`), retryable: the row was
written by a newer binary (a rolling deploy or a rollback). The body carries no infrastructure
detail. SQLite answers the same reply (`databaseReplyAt`, through `faultError`). -/
def versionAheadReply (format : BodyFormat) (codecs : Contract.Http.Codecs) : Res :=
  (failureReply format codecs (Contract.CallError.versionAhead : Contract.CallError Empty)).setHeader
    "retry-after" "1"

/-- A PostgreSQL infrastructure fault, as the route answers it: a version-ahead read is the
`503 storage.version_ahead` reply; any other fault stays a fault, answered by the route's
shared database mapping. -/
def postgresFaultReply (format : BodyFormat) (codecs : Contract.Http.Codecs) (fault : DbFault) :
    Except DbFault Res :=
  if fault.isVersionAhead then .ok (versionAheadReply format codecs) else .error fault

/-! ## Request answers -/

private abbrev PgProgram (s : Type) [IsSchema s] (k : Contract.OperationKind) (Scope E : Type) :=
  ExceptT (Contract.CallError E) (Program (LeanDb.Native.storageResources s) (accessOf k) Scope)

private def sampleClock (env : Env) : Except (Contract.CallError E) Instant :=
  (Instant.ofEpochSeconds (Int.ofNat env.now)).mapError (fun _ => fault "clock.invalid")

/-- The stored hash of a profile's authored credential, read through `link`, as a portable
program (the SQLite runtime's `storedHash`: no unique on the credential's profile field is
assumed, so this is the credential table's id-ordered scan). -/
def storedHashProgram {s T C Scope} {access : Access} [IsSchema s] [LeanDb.Model.Entity C]
    (credentials : LeanDb.Native.EntityStorage s C) (link : CredentialLink C T) (profile : Ontology.Ref T) :
    Program (LeanDb.Native.storageResources s) access Scope (Option String) := do
  let rows ← Program.request (StorageRequest.select (resources := LeanDb.Native.storageResources s)
    (Scope := Scope) (access := access) credentials)
  return (rows.find? fun row => link.profile.get row.value == profile).map fun row =>
    Ontology.Trusted.passwordHashText (link.hash.get row.value)

/-- Requests of a query, on PostgreSQL. -/
def postgresQueryAlgebra {s E} [IsSchema s] (env : Env) :
    Algebra (PgProgram s .query Unit E) .query Unit (resources s) where
  request
    | .now => ExceptT.mk (pure (sampleClock env))
    | .storage req => liftM (Program.request req)

/-- Requests of a command, on PostgreSQL: storage goes to LeanDB's interpreter; the KDF requests
are answered from the preparation made before the transaction; `startSession` inserts the
prepared session row in the operation's own transaction. Without a preparation (an operation
assembled without authored authentication) they fail closed, as on SQLite. -/
def postgresCommandAlgebra {s Scope E} [IsSchema s] (env : Env) (ttl : Nat := 86400)
    (preparation : Option Auth.Preparation := none) :
    Algebra (PgProgram s .command Scope E) .command Scope (resources s) where
  request
    | .now => ExceptT.mk (pure (sampleClock env))
    | .storage req => liftM (Program.request req)
    | .hashPassword password =>
      match preparation.bind (·.hashOf password) with
      | some hash => pure (Ontology.Trusted.passwordHash hash)
      | none => throw (fault "auth.preparation_required" : Contract.CallError E)
    | @RequestF.verifyCredential _ _ _ _ _ instanceC credentials link subject password =>
      match preparation, subject with
      | none, _ => throw (fault "auth.preparation_required" : Contract.CallError E)
      | some _, none => pure none
      | some prepared, some row => do
        let stored ← ExceptT.lift (letI := instanceC; storedHashProgram (Scope := Scope)
          (access := accessOf .command) credentials link row.id)
        pure (if prepared.verdict row.id.key password stored then some row.id else none)
    | @RequestF.startSession _ _ _ _ _ store subject =>
      match preparation with
      | none => throw (fault "auth.preparation_required" : Contract.CallError E)
      | some prepared => do
        match ← ExceptT.lift (store.startSessionProgram (E := E) (Scope := Scope) env prepared.session subject ttl) with
        | .error error => throw error
        | .ok () => pure (Ontology.Trusted.session subject)
    -- The call runs between the snapshot and the transaction (`LeanApi.Native.External`);
    -- reaching it inside the transaction means a write came first.
    | @RequestF.external _ _ _ _ _ => throw (fault "op.write_before_external" : Contract.CallError E)

/-! ## Actors -/

/-- How a PostgreSQL route resolves its actor: a portable program run in the operation's own
snapshot (a query) or transaction (a command); `mutation` asks for a command's Origin and
CSRF checks. -/
abbrev PostgresActor (s : Type) [IsSchema s] (Actor : Type → Type) (E : Type) : Type 1 :=
  {Scope : Type} → {access : Access} → Env → Req → Bool →
    Program (LeanDb.Native.storageResources s) access Scope (Contract.CallResult (Actor Scope) E)

/-- An app with no accounts: no actor to resolve, presented credentials ignored. -/
def PostgresActor.none {s E} [IsSchema s] : PostgresActor s (fun _ => Unit) E :=
  fun _ _ _ => pure (.ok ())

/-- An app with accounts: the actor dictionary's resolution over the app's session storage. -/
def PostgresActor.ofContext {s Profile Actor E} [IsSchema s] [LeanDb.Model.Entity Profile]
    [ActorContext Actor Profile] (context : Context s Profile) : PostgresActor s Actor E :=
  fun env req mutation => ActorContext.resolveProgram context.store context.cookies env req mutation

/-! ## Programs -/

private def queryProgram {s Actor I O E} [IsSchema s]
    (operation : LeanApi.Core.Operation .query Actor I O E)
    (requirements : operation.Requirements (resources s)) (actor : PostgresActor s Actor E)
    (env : Env) (req : Req) (input : I) :
    Program (LeanDb.Native.storageResources s) .query Unit (Contract.CallResult O E) := do
  match ← actor (Scope := Unit) (access := .query) env req false with
  | .error error => return .error error
  | .ok resolved =>
    let result ← (Flow.run (postgresQueryAlgebra env) (operation.bodyWithResources requirements resolved input)).run
    return match result with
    | .error err => .error err
    | .ok value => value.mapError Contract.CallError.domain

private def commandProgram {s Actor I O E Scope} [IsSchema s]
    (operation : LeanApi.Core.Operation .command Actor I O E)
    (requirements : operation.Requirements (resources s)) (actor : PostgresActor s Actor E)
    (env : Env) (req : Req) (input : I) :
    Program (LeanDb.Native.storageResources s) .command Scope (Contract.CallResult O E) := do
  match ← actor (Scope := Scope) (access := .command) env req true with
  | .error error => return .error error
  | .ok resolved =>
    let result ← (Flow.run (postgresCommandAlgebra env) (operation.bodyWithResources requirements resolved input)).run
    return match result with
    | .error err => .error err
    | .ok value => value.mapError Contract.CallError.domain

/-! ## Endpoints -/

/-- A query on PostgreSQL at an explicit route: one read-only snapshot for the actor and the
flow. A cache policy other than `privateNoStore` (anonymous public queries only) answers
conditional GETs from the entity revisions (`postgresRevisions`). -/
def queryPostgresAt {s Actor I O E} [IsSchema s] (codecs : Contract.Http.Codecs) (binding : RouteBinding)
    (operation : LeanApi.Core.Operation .query Actor I O E)
    (requirements : operation.Requirements (resources s)) (actor : PostgresActor s Actor E)
    (policy : CachePolicy := .privateNoStore) (readEntities : List String := []) : PostgresEndpoint :=
  fun pool fresh req revisions => do
    let contract := operation.contract
    let reply := resultReplyAt binding.format codecs contract (fun _ => 422)
    match inputFromRequest codecs binding contract req with
    | .error response => return .ok response
    | .ok input =>
      let read : IO (Except DbFault Res) := do
        let result ← pool.withReadOnlyConn do
          let env ← liftM fresh
          LeanDb.Postgres.runQuery (queryProgram operation requirements actor env req input)
        return match result with
          | .error err => postgresFaultReply binding.format codecs err.toDbFault
          | .ok (.error err) => .ok (reply (.error (storageFault err)))
          | .ok (.ok value) => .ok (reply value)
      if policy == .privateNoStore || binding.method != .get || (req.method != .get && req.method != .head) then
        return ← read
      LeanApi.Http.cacheQuery policy revisions contract.identity (contract.inputCodec.encode input)
        readEntities req read

/-- A command on PostgreSQL at an explicit route: one transaction for the actor, the flow and
its revision notifications. Any typed failure aborts it. -/
def commandPostgresAt {s Actor I O E} [IsSchema s] (codecs : Contract.Http.Codecs) (binding : RouteBinding)
    (operation : LeanApi.Core.Operation .command Actor I O E)
    (requirements : operation.Requirements (resources s)) (actor : PostgresActor s Actor E) :
    PostgresEndpoint := fun pool fresh req _ => do
  let contract := operation.contract
  let reply := resultReplyAt binding.format codecs contract (fun _ => 422)
  match inputFromRequest codecs binding contract req with
  | .error response => return .ok response
  | .ok input =>
    -- Domain or framework failure aborts the outer transaction and its revision notifications.
    let result ← pool.transaction do
      let env ← liftM fresh
      match ← LeanDb.Postgres.runCommand (fun {Scope} => commandProgram (Scope := Scope)
          operation requirements actor env req input) with
      | .error err => pure (.abort (storageFault err : Contract.CallError E))
      | .ok (.error err) => pure (.abort err)
      | .ok (.ok output) => pure (.commit output)
    return match result with
      | .error err => postgresFaultReply binding.format codecs err.toDbFault
      | .ok result => .ok (reply result)

/-- A query of an app with no accounts (the anonymous actor), with its cache policy. -/
def publicQueryPostgres {s I O E} [IsSchema s] (codecs : Contract.Http.Codecs) (binding : RouteBinding)
    (operation : LeanApi.Core.Operation .query (fun _ => Unit) I O E)
    (requirements : operation.Requirements (resources s)) (cache : QueryCache operation) : PostgresEndpoint :=
  queryPostgresAt codecs binding operation requirements PostgresActor.none cache.policy cache.readEntities

/-- A command of an app with no accounts. -/
def publicCommandPostgres {s I O E} [IsSchema s] (codecs : Contract.Http.Codecs) (binding : RouteBinding)
    (operation : LeanApi.Core.Operation .command (fun _ => Unit) I O E)
    (requirements : operation.Requirements (resources s)) : PostgresEndpoint :=
  commandPostgresAt codecs binding operation requirements PostgresActor.none

/-! ## Authored authentication on PostgreSQL -/

/-- A read request of a command at query access: the probe runs a command's read prefix in a
read-only snapshot. Writes (and locks) have no query form and stop the probe. -/
def readOnlyRequest? {r : StorageResources} {Scope A : Type} :
    StorageRequest r Scope .command A → Option (StorageRequest r Scope .query A)
  | @StorageRequest.find _ _ _ T inst storage id => some (@StorageRequest.find _ _ .query T inst storage id)
  | @StorageRequest.findBy _ _ _ T K inst storage unique lookup key =>
      some (@StorageRequest.findBy _ _ .query T K inst storage unique lookup key)
  | @StorageRequest.select _ _ _ T inst storage => some (@StorageRequest.select _ _ .query T inst storage)
  | @StorageRequest.queryPage _ _ _ T inst storage filters order limit cursor =>
      some (@StorageRequest.queryPage _ _ .query T inst storage filters order limit cursor)
  | @StorageRequest.viewPage _ _ _ T R A inst storage projection joins filters order limit cursor =>
      some (@StorageRequest.viewPage _ _ .query T R A inst storage projection joins filters order limit cursor)
  | @StorageRequest.viewOne _ _ _ T R A inst storage projection joins id filters =>
      some (@StorageRequest.viewOne _ _ .query T R A inst storage projection joins id filters)
  | @StorageRequest.queryCount _ _ _ T inst storage filters =>
      some (@StorageRequest.queryCount _ _ .query T inst storage filters)
  | @StorageRequest.queryDistinct _ _ _ T V inst storage column filters =>
      some (@StorageRequest.queryDistinct _ _ .query T V inst storage column filters)
  | @StorageRequest.linkField _ _ _ E P T V instE instT edges key link targets field column parent =>
      some (@StorageRequest.linkField _ _ .query E P T V instE instT edges key link targets field column parent)
  | @StorageRequest.entityRevision _ _ _ T inst storage =>
      some (@StorageRequest.entityRevision _ _ .query T inst storage)
  | _ => none

private def probeRequest {s A} [IsSchema s] (env : Env) :
    LeanApi.Core.Request Unit .command A (Native.resources s) →
      ExceptT Probe (Program (LeanDb.Native.storageResources s) .query Unit) A
  | .now => match Instant.ofEpochSeconds (Int.ofNat env.now) with
    | .ok now => pure now
    | .error _ => throw .stop
  | .storage req => match readOnlyRequest? req with
    | some read => liftM (Program.request read)
    | none => throw .stop
  | @RequestF.verifyCredential _ _ _ _ _ instanceC credentials link subject _ =>
    match subject with
    | none => throw (.verify none none)
    | some row => do
      let stored ← liftM (letI := instanceC; storedHashProgram (Scope := Unit) (access := .query)
        credentials link row.id)
      throw (.verify (some row.id.key) stored)
  | _ => throw .stop

private def probeAlgebra {s} [IsSchema s] (env : Env) :
    Algebra (ExceptT Probe (Program (LeanDb.Native.storageResources s) .query Unit)) .command Unit (Native.resources s) :=
  ⟨probeRequest env⟩

private def probeProgram {s Profile Actor I O E} [IsSchema s] [LeanDb.Model.Entity Profile]
    [ActorContext Actor Profile] (context : Context s Profile)
    (operation : LeanApi.Core.Operation .command Actor I O E)
    (requirements : operation.Requirements (Native.resources s)) (env : Env) (req : Req) (input : I) :
    Program (LeanDb.Native.storageResources s) .query Unit (Contract.CallResult Probe E) := do
  match ← ActorContext.resolveProgram (Actor := Actor) (Scope := Unit) (access := .query)
      context.store context.cookies env req false with
  | .error error => return .error error
  | .ok actor =>
    match ← (Flow.run (probeAlgebra env) (operation.bodyWithResources requirements actor input)).run with
    | .error probe => return .ok probe
    | .ok _ => return .ok .stop

/-- Preparation before the transaction, as `prepareAuthored` on SQLite: refused requests
(Origin, credentials) do no KDF; each KDF step runs under `KDFGate`; a `.verify` step learns
the profile and stored hash from the flow's read prefix in a read-only snapshot and verifies
against the dummy hash when there is none. An infrastructure fault is returned as such. -/
def preparePostgres {s Profile Actor I O E} [IsSchema s] [LeanDb.Model.Entity Profile]
    [ActorContext Actor Profile] (context : Context s Profile) (pool : LeanDb.Postgres.Pool)
    (fresh : IO Env) (operation : LeanApi.Core.Operation .command Actor I O E)
    (requirements : operation.Requirements (Native.resources s)) (req : Req) (input : I) :
    IO (Except DbFault (Contract.CallResult Auth.Preparation E)) := do
  if let .error error := Auth.anonymousGuard context.cookies req (Auth.tokenRequested req) then
    return .ok (.error (error.mapDomain Empty.elim))
  let fields := operation.contract.inputCodec.encode input
  let mut hashes : List (Password × String) := []
  let mut verifications : List Auth.Verified := []
  for step in operation.metadata.kdf do
    match step with
    | .hash field =>
      let some password := kdfPassword fields field | return .ok (.error (Native.fault "auth.kdf_input_missing"))
      match ← context.kdf.run (E := E) (hashPassword password.value) with
      | .error error => return .ok (.error error)
      | .ok hash => hashes := hashes ++ [(password, hash)]
    | .verify field =>
      let some password := kdfPassword fields field | return .ok (.error (Native.fault "auth.kdf_input_missing"))
      let probed ← pool.withReadOnlyConn do
        let env ← liftM fresh
        LeanDb.Postgres.runQuery (probeProgram context operation requirements env req input)
      let found ← match probed with
        | .error err => return .error err.toDbFault
        | .ok (.error fault) => return .ok (.error (storageFault fault))
        | .ok (.ok (.error error)) => return .ok (.error error)
        | .ok (.ok (.ok probe)) => pure probe
      let (profile, stored) := match found with
        | .verify profile stored => (profile, stored)
        | .stop => (none, none)
      match ← context.kdf.run (E := E) (Auth.verifyPrepared profile password stored context.dummyHash) with
      | .error error => return .ok (.error error)
      | .ok verified => verifications := verifications ++ [verified]
  return .ok (.ok (Auth.Preparation.create hashes verifications (← Auth.prepareSession "")))

private def authoredProgram {s Profile Actor I O E Scope} [IsSchema s] [LeanDb.Model.Entity Profile]
    [ActorContext Actor Profile] (context : Context s Profile)
    (operation : LeanApi.Core.Operation .command Actor I O E)
    (requirements : operation.Requirements (Native.resources s)) (env : Env) (req : Req) (input : I)
    (preparation : Auth.Preparation) :
    Program (LeanDb.Native.storageResources s) .command Scope (Contract.CallResult (O × ReplyEdits) E) := do
  match ← ActorContext.resolveProgram (Actor := Actor) (Scope := Scope) (access := .command)
      context.store context.cookies env req true with
  | .error error => return .error error
  | .ok actor =>
    -- Sign-in rotates the presented session: it is revoked in the same transaction.
    if operation.metadata.establishesSession then
      match Auth.presented context.cookies req with
      | .error error => return .error (error.mapDomain Empty.elim)
      | .ok credential =>
        if let some token := credential.token? then context.store.revokeProgram (Tokens.digest token)
    let result ← (Flow.run (postgresCommandAlgebra env context.ttl (some preparation))
      (operation.bodyWithResources requirements actor input)).run
    match result with
    | .error error => return .error error
    | .ok (.error error) => return .error (.domain error)
    | .ok (.ok output) =>
      let started ← context.store.startedProgram (Scope := Scope) (access := .command) preparation.session
      let edits : ReplyEdits := if !started then {}
        else if Auth.tokenRequested req then preparation.session.tokenEdits
        else preparation.session.replyEdits context.cookies context.ttl
      return .ok (output, edits)

/-- The reply of a committed authored command: the session's cookies, or the token-mode body. -/
private def authoredReply (format : BodyFormat) (codecs : Contract.Http.Codecs)
    (operation : Contract.Operation .command I O E) (output : O) (edits : ReplyEdits) : Res :=
  let reply := match edits.value, format with
    | none, _ => resultReplyAt format codecs operation (fun _ => 422) (.ok output)
    | some edit, .envelope => Res.json (Contract.Http.successResponse codecs
        operation.identity (edit (operation.outputCodec.encode output)))
    | some edit, .plain => Res.json (.mkObj [("ok", edit (operation.outputCodec.encode output))])
  edits.apply reply

/-- An operation that hashes, verifies or starts a session, on PostgreSQL: prepared before the
transaction (`preparePostgres`); in the transaction the presented session is rotated, the flow
runs against the preparation, and the session row is inserted; the session leaves only after
commit (cookies, or the token-mode body). A domain error rolls everything back, the session
row included, and issues no cookie. -/
def authoredCommandPostgresAt {s Profile Actor I O E} [IsSchema s] [LeanDb.Model.Entity Profile]
    [ActorContext Actor Profile] (context : Context s Profile) (codecs : Contract.Http.Codecs)
    (binding : RouteBinding) (operation : LeanApi.Core.Operation .command Actor I O E)
    (requirements : operation.Requirements (Native.resources s)) : PostgresEndpoint :=
  fun pool fresh req _ => do
    let contract := operation.contract
    let reply := resultReplyAt binding.format codecs contract (fun _ => 422)
    match inputFromRequest codecs binding contract req with
    | .error response => return .ok response
    | .ok input =>
      match ← preparePostgres context pool fresh operation requirements req input with
      | .error fault => return postgresFaultReply binding.format codecs fault
      | .ok (.error error) => return .ok (reply (.error error))
      | .ok (.ok preparation) =>
        let result ← pool.transaction do
          let env ← liftM fresh
          match ← LeanDb.Postgres.runCommand (fun {Scope} => authoredProgram (Scope := Scope)
              context operation requirements env req input preparation) with
          | .error err => pure (.abort (storageFault err : Contract.CallError E))
          | .ok (.error err) => pure (.abort err)
          | .ok (.ok (output, edits)) =>
            -- An invalid cookie aborts before commit, exactly as on SQLite.
            if edits.cookies.any (fun cookie => !cookie.valid) then
              pure (.abort (Native.fault "response.invalid_cookie"))
            else pure (.commit (output, edits))
        return match result with
          | .error err => postgresFaultReply binding.format codecs err.toDbFault
          | .ok (.error err) => .ok (reply (.error err))
          | .ok (.ok (output, edits)) => .ok (authoredReply binding.format codecs contract output edits)

/-! ## Revisions and invalidations -/

/-- All revisions are read on one snapshot. `namespace` identifies this database timeline. -/
def postgresRevisions (pool : LeanDb.Postgres.Pool) (cacheNamespace : String) : LeanApi.Http.RevisionSource where
  cacheNamespace
  read entities := do
    let result ← pool.withReadOnlyConn do
      let schema ← LeanDb.Postgres.Schema.currentSchema
      let table := LeanDb.Postgres.Schema.qualified schema LeanDb.Postgres.Schema.entityRevisionsTable
      entities.mapM fun entity => do
        let row ← LeanDb.Postgres.queryOne? s!"SELECT revision FROM {table} WHERE entity = $1" #[.text entity]
        let revision ← match row with
          | none => pure 0
          | some stored => match stored.getAs (α := Nat) 0 with
            | .ok value => pure value
            | .error err => throw err
        pure (entity, revision)
    return result.toOption

/-- Mount a feed already scoped to the selected database schema. The HTTP allowlist
    restricts which entity revisions can be disclosed from it. -/
def postgresInvalidations (feed : LeanDb.Model.InvalidationFeed) (publicEntities : List String)
    (authenticatedEntities : Req → IO (Except LeanApi.Problem (List String)) :=
      fun _ => pure (.error (LeanApi.Problem.make 401))) :
    LeanApi.Http.InvalidationEvents where
  publicEntities
  authenticatedEntities
  feed.subscribe _ entities := do
    let sub ← feed.subscribe entities
    return {
      close := sub.close
      recv := do
        repeat
          let some notice ← sub.recv | return none
          if let .ok event := Invalidation.decode notice.payload then
            return some { entity := event.entity, revision := event.revision } }

/-- The invalidation allowlist of a signed-in request on PostgreSQL: `entities` when the
request presents a live session (cookie or bearer), checked in one read-only snapshot;
otherwise 401. -/
def postgresSessionEntities {s Profile} [IsSchema s] [LeanDb.Model.Entity Profile]
    (context : Context s Profile) (pool : LeanDb.Postgres.Pool) (fresh : IO Env)
    (entities : List String) (req : Req) : IO (Except LeanApi.Problem (List String)) := do
  let result ← pool.withReadOnlyConn do
    let env ← liftM fresh
    LeanDb.Postgres.runQuery (s := s) (Auth.resolveIn (Scope := Unit) context.cookies env req
      context.store.liveProgram)
  return match result with
    | .ok (.ok (.ok (some _))) => .ok entities
    | .ok (.ok _) => .error (LeanApi.Problem.make 401)
    | _ => .error (LeanApi.Problem.make 503)

end LeanApi.Native
