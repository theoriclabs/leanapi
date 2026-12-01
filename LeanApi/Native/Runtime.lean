import LeanApi.Native.Postgres
import LeanApi.Native.Native
import LeanApi.Native.External

/-! # Native assembly: one publication, two backends

Each published operation carries its SQLite program (`Published.runWith`) and its PostgreSQL
endpoint (`Published.postgres`, `LeanApi.Native.Postgres`), built from the same operation,
requirements, route binding and actor dictionary. `Application.routes` serves the former,
`Application.routesPostgres` the latter (`LeanApi.Native.PostgresApp`). A command that calls
`External.run` runs in three phases on both (`LeanApi.Native.External`), with the
implementations `app%` bound for the capabilities it uses (`externals`). -/

namespace LeanApi.Native
open LeanApi LeanDb LeanDb.Model LeanApi.Core

private def resolveRead {s Profile Actor Scope E} [IsSchema s] [LeanDb.Model.Entity Profile]
    [Native.ActorContext Actor Profile] (context : Context s Profile) (env : Env) (req : Req)
    (mutation : Bool) : Read s (Contract.CallResult (Actor Scope) E) :=
  Native.ActorContext.resolve context.store context.cookies env req mutation

private def resolveCommand {s Profile Actor Scope E} [IsSchema s] [LeanDb.Model.Entity Profile]
    [Native.ActorContext Actor Profile] (context : Context s Profile) (env : Env) (req : Req) :
    Native.CommandM Scope s E (Actor Scope) :=
  (Txn.ofRead (resolveRead context env req true)).orAbort id

/-! ## Authored authentication on SQLite: the probe (see `LeanApi.Native.Context`) -/

/-- A read step of the prefix, in the snapshot; a write stops the probe. -/
private def probeStorage {s A} [IsSchema s] :
    StorageRequest (LeanDb.Native.storageResources s) Unit .command A → ExceptT Probe (Read s) A
  | @StorageRequest.find _ _ _ _ inst storage reference =>
    letI := inst
    match storage.find reference with
    | .ok program => liftM program
    | .error _ => throw .stop
  | @StorageRequest.findBy _ _ _ _ _ inst storage _ lookup key => do
    letI := inst
    match ← liftM (storage.findBy lookup key) with
    | .ok row => pure row
    | .error _ => throw .stop
  | @StorageRequest.select _ _ _ _ inst storage => do
    letI := inst
    match ← liftM storage.select with
    | .ok rows => pure rows
    | .error _ => throw .stop
  | @StorageRequest.linkField _ _ _ _ _ _ _ _ _ _ _ link targets _ column parent =>
    match link.project targets column parent with
    | .error _ => throw .stop
    | .ok program => liftM program
  | _ => throw .stop

private def probeRequest {s A} [IsSchema s] (env : Env) :
    LeanApi.Core.Request Unit .command A (Native.resources s) → ExceptT Probe (Read s) A
  | .now => match Instant.ofEpochSeconds (Int.ofNat env.now) with
    | .ok now => pure now
    | .error _ => throw .stop
  | .storage req => probeStorage req
  | @RequestF.verifyCredential _ _ _ _ _ instanceC credentials link subject _ => do
    letI := instanceC
    match subject with
    | none => throw (.verify none none)
    | some row => do
      match ← liftM (Native.storedHash (E := Empty) credentials link row.id) with
      | .ok stored => throw (.verify (some row.id.key) stored)
      | .error _ => throw .stop
  | _ => throw .stop

private def probeAlgebra {s} [IsSchema s] (env : Env) :
    Algebra (ExceptT Probe (Read s)) .command Unit (Native.resources s) :=
  ⟨probeRequest env⟩

/-- Preparation before writer admission. Refused requests (Origin, credentials) do no KDF. -/
def prepareAuthored {s Profile Actor I O E} [IsSchema s] [LeanDb.Model.Entity Profile]
    [actorContext : Native.ActorContext Actor Profile] (context : Context s Profile)
    (operation : LeanApi.Core.Operation .command Actor I O E)
    (requirements : operation.Requirements (Native.resources s)) (req : Req) (input : I) :
    IO (Contract.CallResult Auth.Preparation E) := do
  if let .error error := Auth.anonymousGuard context.cookies req (Auth.tokenRequested req) then
    return .error (error.mapDomain Empty.elim)
  let fields := operation.contract.inputCodec.encode input
  let mut hashes : List (Password × String) := []
  let mut verifications : List Auth.Verified := []
  for step in operation.metadata.kdf do
    match step with
    | .hash field =>
      let some password := kdfPassword fields field | return .error (Native.fault "auth.kdf_input_missing")
      match ← context.kdf.run (E := E) (hashPassword password.value) with
      | .error error => return .error error
      | .ok hash => hashes := hashes ++ [(password, hash)]
    | .verify field =>
      let some password := kdfPassword fields field | return .error (Native.fault "auth.kdf_input_missing")
      let probe : Env → Read s (Contract.CallResult Probe E) := fun env => do
        match ← Native.ActorContext.resolve (Actor := Actor) (Scope := Unit) context.store context.cookies env req false with
        | .error error => return .error error
        | .ok actor =>
          match ← (Flow.run (probeAlgebra env) (operation.bodyWithResources requirements actor input)).run with
          | .error probe => return .ok probe
          | .ok _ => return .ok .stop
      -- The SQLite probe; an app served on PostgreSQL prepares with `preparePostgres`.
      let some dc := context.dc | return .error (Native.fault "storage.unavailable")
      let found ← match ← dc.read (Read.runPrepared (do context.fresh) probe) with
        | .error .busy => return .error (Native.fault "storage.busy" 503)
        | .error .stopped | .ok (.error _) => return .error (Native.fault "storage.unavailable")
        | .ok (.ok (.error fault)) =>
          return .error (if fault matches .corruption _ then faultError fault
            else Native.fault "storage.unavailable" (faultStatusOf fault))
        | .ok (.ok (.ok (.error error))) => return .error error
        | .ok (.ok (.ok (.ok probe))) => pure probe
      let (profile, stored) := match found with
        | .verify profile stored => (profile, stored)
        | .stop => (none, none)
      match ← context.kdf.run (E := E) (Auth.verifyPrepared profile password stored context.dummyHash) with
      | .error error => return .error error
      | .ok verified => verifications := verifications ++ [verified]
  return .ok (Auth.Preparation.create hashes verifications (← Auth.prepareSession ""))

/-- A plain operation that hashes, verifies or starts a session: prepared before admission;
in the transaction, a presented session is rotated, the flow runs against the preparation,
and the session it started is delivered after commit (cookie, or token-mode body). -/
def assembleAuthoredAt {s Profile Actor I O E} [IsSchema s] [LeanDb.Model.Entity Profile]
    [actorContext : Native.ActorContext Actor Profile] (context : Context s Profile) (codecs : Contract.Http.Codecs)
    (binding : RouteBinding) (operation : LeanApi.Core.Operation .command Actor I O E)
    (requirements : operation.Requirements (Native.resources s)) : Published s :=
  TrustedAdapter.preparedCommandAt codecs operation.contract
    (prepareAuthored context operation requirements)
    (fun env req input preparation => do
      let actor ← resolveCommand (Actor := Actor) context env req
      if operation.metadata.establishesSession then
        match Auth.presented context.cookies req with
        | .error error => Txn.throw (error.mapDomain Empty.elim)
        | .ok credential =>
          if let some token := credential.token? then context.store.revoke (Tokens.digest token)
      match ← Flow.run (Native.commandAlgebra env context.ttl (some preparation))
          (operation.bodyWithResources requirements actor input) with
      | .error error => Txn.throw (.domain error)
      | .ok output =>
        let started ← Txn.ofRead (context.store.started preparation.session)
        let edits : ReplyEdits := if !started then {}
          else if Auth.tokenRequested req then preparation.session.tokenEdits
          else preparation.session.replyEdits context.cookies context.ttl
        return (output, edits))
    (fun _ => 422) binding |>.withPostgres
      (authoredCommandPostgresAt context codecs binding operation requirements)

/-- Publish a generated command at an explicit route (see `route_binding%`). Operations that
call `External.run` run in three phases with the implementations in `externals`; operations
that reach KDF steps or start a session take the prepared path. (An operation that does both
fails closed: its KDF steps have no preparation, `auth.preparation_required`.) -/
def assembleCommandAt {s Profile Actor I O E} [IsSchema s] [LeanDb.Model.Entity Profile]
    [actorContext : Native.ActorContext Actor Profile] (context : Context s Profile) (codecs : Contract.Http.Codecs)
    (binding : RouteBinding) (operation : LeanApi.Core.Operation .command Actor I O E)
    (requirements : operation.Requirements (Native.resources s))
    (externals : List ExternalBinding := []) : Published s :=
  if !operation.metadata.uses.isEmpty then
    (stagedCommandAt codecs binding operation requirements
      (fun env req => resolveRead (Actor := Actor) context env req true) (resolveCommand (Actor := Actor) context)
      externals).withPostgres
        (stagedCommandPostgresAt codecs binding operation requirements (PostgresActor.ofContext context) externals)
  else if operation.metadata.kdf.isEmpty && !operation.metadata.establishesSession then
    (publishCommandWithResourcesAt codecs operation requirements (resolveCommand (Actor := Actor) context)
      (fun env => Native.commandAlgebra env) (fun _ => 422) binding).withPostgres
        (commandPostgresAt codecs binding operation requirements (PostgresActor.ofContext context))
  else assembleAuthoredAt context codecs binding operation requirements

/-- Publish a generated query at an explicit route; GET is allowed only here. -/
def assembleQueryAt {s Profile Actor I O E} [IsSchema s] [LeanDb.Model.Entity Profile]
    [actorContext : Native.ActorContext Actor Profile] (context : Context s Profile) (codecs : Contract.Http.Codecs)
    (binding : RouteBinding) (operation : LeanApi.Core.Operation .query Actor I O E)
    (requirements : operation.Requirements (Native.resources s)) : Published s :=
  (publishQueryCheckedWithResourcesAt codecs operation requirements
    (fun env req => resolveRead (Actor := Actor) context env req false) Native.queryAlgebra
    (fun _ => 422) binding).withPostgres
      (queryPostgresAt codecs binding operation requirements (PostgresActor.ofContext context))

/-! ## Apps with no accounts

An app with no accounts (`app% Name where api := api`) has no credential, no session table
and no actor: each of its operations takes none (`Unit`). Two rules follow, recorded next to
decision 9:

* **Presented credentials are ignored, not refused.** The app issues none, so a cookie or an
  `Authorization` header can name nobody and authorize nothing. A browser also sends a host's
  cookies to every port of that host, so refusing them would break requests that carry
  another local app's cookies.
* **Commands need no Origin or CSRF check.** Those checks stop a cross-site page from using a
  visitor's ambient credential, or from planting one (decision 9). Without accounts there is
  none, so a cross-site request can do only what any client can, such as `curl -X POST`. -/

/-- An operation of an app with no accounts must not hash, verify or start a session: there is
no credential or session table to answer it. Refused when the app is assembled. -/
def requireNoAccounts (operation : LeanApi.Core.Operation k Actor I O E) : Ontology.Validation Unit :=
  if operation.metadata.kdf.isEmpty && !operation.metadata.establishesSession then .ok ()
  else .error (Ontology.ValidationErrors.single "app.accounts_required"
    (params := [("operation", operation.contract.identity.namespaceName ++ "." ++ operation.contract.identity.name)]))

/-- Publish a command of an app with no accounts at an explicit route: no actor to resolve, no
Origin or CSRF check, presented credentials ignored. A command that calls `External.run` runs in
three phases with the implementations in `externals`. -/
def assemblePublicCommandAt {s I O E} [IsSchema s] (codecs : Contract.Http.Codecs) (binding : RouteBinding)
    (operation : LeanApi.Core.Operation .command (fun _ => Unit) I O E)
    (requirements : operation.Requirements (Native.resources s))
    (externals : List ExternalBinding := []) : Published s :=
  if !operation.metadata.uses.isEmpty then
    (stagedCommandAt codecs binding operation requirements (fun _ _ => Read.pure (.ok ()))
      (fun _ _ => pure ()) externals).withPostgres
        (stagedCommandPostgresAt codecs binding operation requirements PostgresActor.none externals)
  else
  (publishCommandWithResourcesAt codecs operation requirements (fun _ _ => pure ())
    (fun env => Native.commandAlgebra env) (fun _ => 422) binding).withPostgres
      (publicCommandPostgres codecs binding operation requirements)

/-- Publish a query of an app with no accounts at an explicit route (GET allowed). -/
def assemblePublicQueryAt {s I O E} [IsSchema s] (codecs : Contract.Http.Codecs) (binding : RouteBinding)
    (operation : LeanApi.Core.Operation .query (fun _ => Unit) I O E)
    (requirements : operation.Requirements (Native.resources s))
    (cache : QueryCache operation := by first | infer_instance | exact ⟨.privateNoStore, []⟩) : Published s :=
  let cache := { cache with readEntities := (operation.metadata.readEntities ++ cache.readEntities).eraseDups }
  let publication := if cache.policy == .privateNoStore then
    publishQueryCheckedWithResourcesAt codecs operation requirements (fun _ _ => pure (.ok ()))
      Native.queryAlgebra (fun _ => 422) binding
  else
    TrustedAdapter.cachedQueryAt codecs operation
      (fun env input => queryFlowCheckedWithResources operation requirements (fun _ _ => pure (.ok ()))
        Native.queryAlgebra env {} input)
      (fun _ => 422) binding cache.policy cache.readEntities
  publication.withPostgres (publicQueryPostgres codecs binding operation requirements cache)

/-- An explicitly public query in an app with accounts has request-independent output.
Private queries retain the normal handling of presented credentials. -/
def assembleAnonymousQueryAt {s Profile I O E} [IsSchema s] [LeanDb.Model.Entity Profile]
    (context : Context s Profile) (codecs : Contract.Http.Codecs)
    (binding : RouteBinding) (operation : LeanApi.Core.Operation .query (fun _ => Unit) I O E)
    (requirements : operation.Requirements (Native.resources s))
    (cache : QueryCache operation := by first | infer_instance | exact ⟨.privateNoStore, []⟩) : Published s :=
  if cache.policy == .privateNoStore then assembleQueryAt context codecs binding operation requirements
  else assemblePublicQueryAt codecs binding operation requirements cache

end LeanApi.Native
