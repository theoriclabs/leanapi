import LeanApi.Native.App

/-! An opt-in description and page host for proved `DbEndpoint`s. The same
endpoint and program run in the database API and in the combined service. -/
namespace LeanApi
open Lean LeanDb Ontology

/-- A read-only snapshot on the same connection pool that serves the proved API. -/
structure DbPreload (s : Type) [IsSchema s] where
  run : {A : Type} → Read s A → IO (Except DbFault A)

def DbConns.preload {s : Type} [IsSchema s] (dc : DbConns) : DbPreload s where
  run query := do
    match ← dc.read (Read.run query) with
    | .error .busy => return .error (.locking "reader queue full")
    | .error .stopped => return .error (.io "reader stopped")
    | .ok (.error err) => return .error (DbFault.ofDbError err)
    | .ok (.ok value) => return value

structure DbPageRoute (s : Type) [IsSchema s] where
  path : String
  handler : DbPreload s → Req → IO Res

/-- A checked descriptor for a proved endpoint. The descriptor does not participate
    in `step`, transaction semantics, or any of the endpoint's proofs. -/
structure DbContractEntry (s : Type) [IsSchema s] where
  private mk ::
  endpoint : DbEndpoint s
  publicInfo : Publication.PublicOperation
  errors : Contract.Http.ErrorStatus
  binding : Native.RouteBinding
  readEntities : List String := []
  writeEntities : List String := []
  cachePolicy : LeanApi.Core.CachePolicy := .privateNoStore
  cacheInput : Option (Req → Except Res Json) := none

namespace DbContractEntry

variable {s : Type} [IsSchema s]

/-- Pair an existing proved endpoint with its externally implemented contract wire
    format. Route, input binding and operation effect are checked before publication. -/
def attach (endpoint : DbEndpoint s) (binding : Native.RouteBinding)
    (operation : Contract.Operation kind I O E) (status : E → Nat)
    (readEntities writeEntities : List String := []) (metadata : Publication.PublicMetadata := {}) :
    Validation (DbContractEntry s) := do
  let writes := endpoint.effect == .writes
  if let .error errors := operation.identity.validate then return ← .error errors
  if writes != (kind == .command) || (kind == .query && !writeEntities.isEmpty) then
    Validation.fail "operation.kind_mismatch"
  if let .error errors := binding.validate writes operation.inputCodec.schema then return ← .error errors
  if endpoint.method != binding.method || endpoint.template != binding.routerTemplate ||
      endpoint.pathArity != binding.params.length ||
      !(binding.maxBodyBytes.all (· == endpoint.bodyLimit)) then
    Validation.fail "http.db_contract_route_mismatch" [] [("path", binding.path)]
  let binding := { binding with maxBodyBytes := some endpoint.bodyLimit }
  return {
    endpoint, binding, readEntities, writeEntities
    publicInfo := ⟨operation.describe, binding.publicHttp, metadata⟩
    errors := Contract.Http.ErrorStatus.ofOperation operation status }

/-- A typed public GET over a native `Read`, including `schema%` view queries.
    The read takes only decoded input, so an explicitly cacheable query has no request authority. -/
def publicQuery (codecs : Contract.Http.Codecs) (binding : Native.RouteBinding)
    (operation : Contract.Operation .query I O E) (status : E → Nat)
    (read : I → Read s (Contract.CallResult O E)) (reads : List String := [])
    (policy : LeanApi.Core.CachePolicy := .privateNoStore) : Validation (DbContractEntry s) := do
  unless binding.method == .get do Validation.fail "http.db_contract_query_requires_get"
  let decode := Native.inputFromRequest codecs binding operation
  let reply := Native.resultReplyAt binding.format codecs operation status
  let program := fun (req : Req) => match decode req with
    | .ok input => reply <$> read input
    | .error res => pure res
  let endpoint : DbEndpoint s := {
    method := .get
    template := binding.routerTemplate
    step := fun _ req st => (Read.denote (program req) st, st)
    effect := .reads
    pathArity := binding.params.length
    inputs := binding.params
    bodyLimit := binding.maxBodyBytes.getD (1024 * 1024)
    step_safe := fun _ _ _ _ => rfl
    Preserved := fun _ => True
    step_preserved := fun _ _ _ _ _ h => h
    Isolated := fun R => ∀ env req left right, R env req left right →
      Read.denote (program req) left = Read.denote (program req) right
    step_isolated := fun _ h env req left right related => h env req left right related
    prog := fun _ req => program req
    prog_denote := fun _ _ _ => rfl }
  let entry ← attach endpoint binding operation status reads
  return { entry with cachePolicy := policy, cacheInput := some fun req => operation.inputCodec.encode <$> decode req }

private def policyName : LeanApi.Core.CachePolicy → String
  | .privateNoStore => "privateNoStore"
  | .publicRevalidate .. => "publicRevalidate"
  | .publicETag .. => "publicETag"

def describe (entry : DbContractEntry s) : Json :=
  entry.publicInfo.toJson.setObjVal! "http" (entry.binding.toJson
    |>.setObjVal! "cachePolicy" (.str (policyName entry.cachePolicy))
    |>.setObjVal! "readEntities" (toJson entry.readEntities)
    |>.setObjVal! "writeEntities" (toJson entry.writeEntities))

private def route (entry : DbContractEntry s) (dc : DbConns) (fresh : IO Env)
    (http : Native.HttpOptions) : Route :=
  let endpoint := entry.endpoint
  { method := endpoint.method
    template := endpoint.template
    bodyLimit := endpoint.bodyLimit
    handler := fun req => do
      let req := { req with params := req.params ++ Retry.routeParams endpoint.method endpoint.template endpoint.inputs }
      let execute := DbProg.execWithEnv dc fresh (fun env => endpoint.prog env req)
      let result ← match entry.cachePolicy, entry.cacheInput with
        | .privateNoStore, _ | _, none => execute
        | policy, some input => match input req with
          | .error res => pure (.ok res)
          | .ok value =>
            Http.cacheQuery policy http.revisions entry.publicInfo.operation.identity value entry.readEntities req execute
      return match result with
        | .ok res => res
        | .error fault => Native.databaseReplyAt entry.binding.format fault }

end DbContractEntry

/-- A checked set of opted-in contracts and the application's other proved routes. -/
structure DbContractApp (s : Type) [IsSchema s] where
  private mk ::
  entries : List (DbContractEntry s)
  other : DbApi s

namespace DbContractApp
variable {s : Type} [IsSchema s]

def create (entries : List (DbContractEntry s)) (other : DbApi s := []) : Validation (DbContractApp s) := do
  let ids := entries.map (·.publicInfo.operation.identity)
  unless ids.eraseDups.length == ids.length do Validation.fail "operation.duplicate_identity"
  let routes := (entries.map (·.endpoint) ++ other).map fun endpoint => (endpoint.method, endpoint.template)
  unless (routeErrors ((.get, "/api/manifest") :: (.get, "/_lean/events") :: routes)).isEmpty do
    Validation.fail "http.duplicate_path"
  return ⟨entries, other⟩

def toDbApi (app : DbContractApp s) : DbApi s := app.entries.map (·.endpoint) ++ app.other

def manifest (app : DbContractApp s) : Json :=
  .mkObj [("operations", .arr (app.entries.map (·.describe)).toArray)]

def emitClient (app : DbContractApp s) (out : System.FilePath) : IO Unit :=
  Native.emitRouteClient (app.entries.map fun entry => (entry.publicInfo, entry.errors, entry.binding))
    out (some app.manifest)

def service (app : DbContractApp s) (dc : DbConns) (pages : List (DbPageRoute s) := [])
    (fresh : IO Env := Env.fresh) (http : Native.HttpOptions := {}) : Service :=
  let manifest := Route.get "/api/manifest" fun _ =>
    pure ((Res.json app.manifest).setHeader "cache-control" "private, no-store")
  let api := app.entries.map (fun entry => entry.route dc fresh http) ++
    app.other.map (·.toRouteWithEnv dc fresh IO.eprintln)
  let pages := pages.map fun page => ({ path := page.path, handler := page.handler dc.preload } : Native.PageRoute)
  let events := http.invalidations.toList.map Http.InvalidationEvents.route
  Service.ofRouter (Router.build! (manifest :: Native.withPages api pages ++ events))

end DbContractApp
end LeanApi
