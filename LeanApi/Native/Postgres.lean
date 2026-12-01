import LeanApi.Native.Native
import LeanDb.Postgres

/-! PostgreSQL execution of the same witnessed public flows used by SQLite. -/
namespace LeanApi.Native
open LeanApi LeanApi.Core LeanDb LeanDb.Model

private abbrev PgProgram (s : Type) [IsSchema s] (k : Contract.OperationKind) (Scope E : Type) :=
  ExceptT (Contract.CallError E) (Program (LeanDb.Native.storageResources s) (accessOf k) Scope)

private def sampleClock (env : Env) : Except (Contract.CallError E) Instant :=
  (Instant.ofEpochSeconds (Int.ofNat env.now)).mapError (fun _ => fault "clock.invalid")

private def pgQueryAlgebra {s E} [IsSchema s] (env : Env) :
    Algebra (PgProgram s .query Unit E) .query Unit (resources s) where
  request
    | .now => ExceptT.mk (pure (sampleClock env))
    | .storage req => liftM (Program.request req)

private def pgCommandAlgebra {s Scope E} [IsSchema s] (env : Env) :
    Algebra (PgProgram s .command Scope E) .command Scope (resources s) where
  request
    | .now => ExceptT.mk (pure (sampleClock env))
    | .storage req => liftM (Program.request req)
    | .hashPassword _ => throw (fault "app.accounts_required" : Contract.CallError E)
    | @RequestF.verifyCredential _ _ _ _ _ _ _ _ _ _ => throw (fault "app.accounts_required" : Contract.CallError E)
    | @RequestF.startSession _ _ _ _ _ _ _ => throw (fault "app.accounts_required" : Contract.CallError E)
    -- TODO(THE-288): the three-phase external runtime (`ExternalImpl`); fail closed until then.
    | @RequestF.external _ _ _ _ _ => throw (fault "external.unsupported" : Contract.CallError E)

private def publicQueryProgram {s I O E} [IsSchema s]
    (operation : LeanApi.Core.Operation .query (fun _ => Unit) I O E)
    (requirements : operation.Requirements (resources s)) (env : Env) (input : I) :
    Program (LeanDb.Native.storageResources s) .query Unit (Contract.CallResult O E) := do
  let result ← (Flow.run (pgQueryAlgebra env) (operation.bodyWithResources requirements () input)).run
  return match result with
  | .error err => .error err
  | .ok value => value.mapError Contract.CallError.domain

private def publicCommandProgram {s Scope I O E} [IsSchema s]
    (operation : LeanApi.Core.Operation .command (fun _ => Unit) I O E)
    (requirements : operation.Requirements (resources s)) (env : Env) (input : I) :
    Program (LeanDb.Native.storageResources s) .command Scope (Contract.CallResult O E) := do
  let result ← (Flow.run (pgCommandAlgebra env) (operation.bodyWithResources requirements () input)).run
  return match result with
  | .error err => .error err
  | .ok value => value.mapError Contract.CallError.domain

def publicQueryPostgres {s I O E} [IsSchema s] (codecs : Contract.Http.Codecs) (binding : RouteBinding)
    (operation : LeanApi.Core.Operation .query (fun _ => Unit) I O E)
    (requirements : operation.Requirements (resources s)) (cache : QueryCache operation) : PostgresEndpoint :=
  fun pool fresh req revisions => do
    let contract := operation.contract
    let reply := resultReplyAt binding.format codecs contract (fun _ => 422)
    match inputFromRequest codecs binding contract req with
    | .error response => return .ok response
    | .ok input =>
      let read : IO (Except DbFault Res) := do
        let result ← pool.withReadOnlyConn do
          let env ← liftM fresh
          LeanDb.Postgres.runQuery (publicQueryProgram operation requirements env input)
        return match result with
          | .error err => .error err.toDbFault
          | .ok (.error err) => .ok (reply (.error (storageFault err)))
          | .ok (.ok value) => .ok (reply value)
      if binding.method != .get then return ← read
      LeanApi.Http.cacheQuery cache.policy revisions contract.identity
        (contract.inputCodec.encode input) cache.readEntities req read

def publicCommandPostgres {s I O E} [IsSchema s] (codecs : Contract.Http.Codecs) (binding : RouteBinding)
    (operation : LeanApi.Core.Operation .command (fun _ => Unit) I O E)
    (requirements : operation.Requirements (resources s)) : PostgresEndpoint := fun pool fresh req _ => do
  let contract := operation.contract
  let reply := resultReplyAt binding.format codecs contract (fun _ => 422)
  match inputFromRequest codecs binding contract req with
  | .error response => return .ok response
  | .ok input =>
    -- Domain or framework failure aborts the outer transaction and its revision notifications.
    let result ← pool.transaction do
      let env ← liftM fresh
      match ← LeanDb.Postgres.runCommand (fun {Scope} => publicCommandProgram (Scope := Scope)
          operation requirements env input) with
      | .error err => pure (.abort (storageFault err : Contract.CallError E))
      | .ok (.error err) => pure (.abort err)
      | .ok (.ok output) => pure (.commit output)
    return match result with
      | .error err => .error err.toDbFault
      | .ok result => .ok (reply result)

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
def postgresInvalidations (feed : LeanDb.Model.InvalidationFeed) (publicEntities : List String) :
    LeanApi.Http.InvalidationEvents where
  publicEntities
  feed.subscribe _ entities := do
    let sub ← feed.subscribe entities
    return {
      close := sub.close
      recv := do
        repeat
          let some notice ← sub.recv | return none
          if let .ok event := Invalidation.decode notice.payload then
            return some { entity := event.entity, revision := event.revision } }

end LeanApi.Native
