import LeanApi.Core
import LeanApi.Native.Runtime
import LeanApi.Native.Routes
import LeanApi.Native.Principal
import LeanApi.Native.AuthDeriving
import LeanApi.Native.Gateway
import LeanApi.Native.External
import LeanDb.Typed.Gate
import LeanContract.Generate

/-! # The native app: `app%`

```lean
-- An API with accounts: the credential is the domain's `credential C.profile C.hash`.
app% server where
  authentication := Member with Login
  api := api
  migrations := [addShelf := Book.addField shelf (fill := .general)]

-- An API with no accounts.
app% counters where
  api := api

-- Users signed in at a gateway (an identity provider at the edge): no password table.
app% site where
  authentication := gateway Viewer
  api := api

def main (args : List String) : IO UInt32 := server.main args
```

`app%` derives the native schema (`native_schema%`, from the domain entities of the api's
namespace, plus the session table of an app with accounts), the migrations it lists, and one
constant: `Name : NativeApp …` (accounts), `Name : GatewayApp …` (a gateway) or
`Name : PublicApp …` (no accounts). `Name.main` (`LeanApi.Native.PostgresApp`) runs LeanDB's
migration gate and serves the api's routes, on SQLite, or on PostgreSQL when
`LEANAPP_POSTGRES_URL` is set.

An operation that calls `External.run C` (`f.uses`) is served with the `ExternalImpl C` instance
in scope at `app%` (`LeanApi.Native.External`): `app%` fails to compile when a capability an
operation uses has none.

The domain entities are those declared in the api's namespace and those nested under them: an
entity is stored when every name between the api's namespace and the entity is a type. For
`Domain.api` that is `Domain.Organization`, its part `Domain.Organization.Membership`, and
`Domain.AgentRun.Attempt.Lease`; not `Domain.V1.Organization`, whose `Domain.V1` is a namespace
(`isDomainEntity`).

Pages are LeanReact's: a `NativeApp`/`PublicApp` carries `pages`, extra GET routes served next to
the api, negotiated with a GET endpoint on the same path (`Accept: text/html` gets the page). -/

namespace LeanApi.Native
open LeanApi LeanDb LeanDb.Model LeanApi.Core

structure AppConfig where
  database : System.FilePath := "app.sqlite"
  /-- The IPv4 address to listen on. `0.0.0.0` accepts connections from other machines, as a
  container host needs. -/
  host : String := "127.0.0.1"
  port : UInt16 := 8080
  origin : Option String := none
  development : Bool := true
  clockFile : Option System.FilePath := none
  postgresUrl : Option String := none

/-- A GET route served next to the api (a page, an asset). When a GET endpoint has the same
path shape, a navigation (`Accept: text/html`) gets this route and any other client the
endpoint. -/
structure PageRoute where
  /-- A `:name` template, as in an `Api` (`/books/:book`). -/
  path : String
  handler : Req → IO Res

/-- An app with accounts: the api's routes over schema `s`, its session storage over profile
entity `Profile`, and its migrations. -/
structure NativeApp (s Profile : Type) [IsSchema s] [LeanDb.Model.Entity Profile] : Type 1 where
  profile : LeanDb.Native.EntityStorage s Profile
  store : Auth.Storage s Profile profile
  build : Context s Profile → Contract.Http.Codecs → Ontology.Validation (Application s)
  /-- The published operations with their routes, in api order. -/
  descriptions : List (LeanApi.Publication.PublicOperation × Contract.Http.ErrorStatus × RouteBinding)
  /-- The operations whose flow starts a session (`Auth.startSession`): a browser that calls
  one is signed in by its reply. -/
  authOperations : List Contract.OperationId := []
  /-- The progress schema of each operation that streams progress (one that calls
  `External.run`), for the generated client and its manifest. -/
  progress : List (Contract.OperationId × Ontology.WireSchema) := []
  /-- Declared schema migrations (`migration%`), handed to LeanDB's startup gate. -/
  migrations : List LeanDb.SchemaMigration := []
  /-- Extra GET routes (LeanReact's pages and assets); see `PageRoute`. -/
  pages : Context s Profile → List PageRoute := fun _ => []
  /-- The host owns any shared listener supplied here. -/
  http : Context s Profile → HttpOptions := fun _ => {}

def describeAt (binding : RouteBinding) (operation : LeanApi.Core.Operation k Actor I O E) :
    LeanApi.Publication.PublicOperation × Contract.Http.ErrorStatus × RouteBinding :=
  ({ operation := operation.contract.describe, http := binding.publicHttp, metadata := Published.operationMetadata operation },
    Contract.Http.ErrorStatus.ofOperation operation.contract (fun _ => 422), binding)

/-- The progress schema an operation streams, if it calls `External.run`. -/
def progressOf (operation : LeanApi.Core.Operation k Actor I O E) :
    Option (Contract.OperationId × Ontology.WireSchema) :=
  operation.progressCodec.map fun codec => (operation.contract.identity, codec.schema)

private def contractCodecs : IO Contract.Http.Codecs :=
  match Contract.Http.codecs with
  | .ok codecs => pure codecs
  | .error _ => throw (IO.userError "contract codec assembly failed")

/-- The generated client for the api's routes (templates, GET, plain bodies): each route as a
`ClientRoute`, with the served manifest embedded verbatim, and the progress codec of each
command that streams progress (`progress`; `call(…, { onProgress, signal })`). -/
def emitRouteClient (descriptions : List (LeanApi.Publication.PublicOperation × Contract.Http.ErrorStatus × RouteBinding))
    (out : System.FilePath) (manifestOverride : Option Lean.Json := none)
    (progress : List (Contract.OperationId × Ontology.WireSchema) := []) : IO Unit := do
  let codecs ← contractCodecs
  let routes := descriptions.map fun (operation, _, route) =>
    ({ identity := operation.operation.identity, method := route.methodName, path := route.path,
       params := route.params, queryParams := route.queryParams, body := match route.format with | .plain => "plain" | .envelope => "envelope" } :
      Contract.Generate.ClientRoute)
  -- The served manifest (`Application.manifestJson`): `http`, then `progress` when streamed.
  let manifest : Lean.Json := .mkObj [("operations", .arr (descriptions.map fun (operation, _, route) =>
    let json := operation.toJson.setObjVal! "http" route.toJson
    match progress.lookup operation.operation.identity with
    | some schema => json.setObjVal! "progress" schema.toJson
    | none => json).toArray)]
  Contract.Generate.emitClient (descriptions.map (·.1)) codecs (descriptions.map (·.2.1)) out "./runtime"
    (routes := routes) (manifestOverride := some (manifestOverride.getD manifest)) (progressSchemas := progress)

def NativeApp.emitClient {s Profile} [IsSchema s] [LeanDb.Model.Entity Profile]
    (app : NativeApp s Profile) (out : System.FilePath) : IO Unit :=
  emitRouteClient app.descriptions out (progress := app.progress)

/-- The request clock: the system clock, or (tests) the seconds in a file. -/
def clock (path : Option System.FilePath) : IO Env := do
  match path with
  | none => Env.fresh
  | some path =>
    let text ← IO.FS.readFile path
    let some now := text.trimAscii.toString.toNat? | throw (IO.userError "invalid injected clock")
    pure { now }

private def cli (config : AppConfig) : List String → IO AppConfig
  | [] => pure config
  | "--database" :: value :: rest => cli {config with database := value} rest
  | "--postgres-url" :: value :: rest => cli {config with postgresUrl := some value} rest
  | "--clock-file" :: value :: rest => cli {config with clockFile := some value} rest
  | "--host" :: value :: rest => cli {config with host := value} rest
  | "--port" :: value :: rest => do
    let some port := value.toNat? | throw (IO.userError "invalid port")
    if port == 0 || port > 65535 then throw (IO.userError "invalid port")
    cli {config with port := UInt16.ofNat port} rest
  | _ => throw (IO.userError "unsupported app arguments")

/-- `LEANAPP_*` overrides, applied over the authored configuration. -/
def configure (config : AppConfig) : IO AppConfig := do
  let mut args := []
  for (key, option) in [("LEANAPP_DATABASE", "--database"), ("LEANAPP_CLOCK_FILE", "--clock-file"),
      ("LEANAPP_HOST", "--host"), ("LEANAPP_PORT", "--port"),
      ("LEANAPP_POSTGRES_URL", "--postgres-url")] do
    if let some value ← IO.getEnv key then args := args ++ [option, value]
  cli config args

/-- A navigation request: the client lists `text/html` in Accept. `fetch` defaults to
`*/*`, and curl to `*/*`, so both reach the endpoint. -/
def acceptsHtml (req : Req) : Bool :=
  LeanApi.Http.prefersMedia req "text/html" "application/json"

/-- Apps with plain routes answer framework failures, unknown paths included, in the
`{"error": …}` envelope. -/
def Application.bodyFormat {s} [IsSchema s] (publication : Application s) : BodyFormat :=
  if publication.bindings.any (·.format == .plain) then .plain else .envelope

/-- The served routes, with framework failures (an unknown path, a body too large, an
infrastructure fault) answered in `format`. -/
def routerService (routes : List Route) (format : BodyFormat) (codecs : Contract.Http.Codecs) : Service :=
  let router := Router.build! routes
  let router := if format == .plain then
      { router with notFound := fun _ => pure (envelopeFailure (Native.fault (Error := Empty) "route.not_found" 404)) }
    else router
  { Service.ofRouter router with
    bodyTooLarge := fun _ _ => failureReply format codecs (Native.fault (Error := Empty) "request.body_too_large" 413)
    errorResponse := fun _ => failureReply format codecs (Native.fault (Error := Empty) "infrastructure.unavailable")
    logErrors := false }

/-- The api's routes and the page routes, a page negotiated with a GET endpoint on the same
path shape. -/
def withPages (api : List Route) (pages : List PageRoute) : List Route :=
  let shape := fun (template : String) => (parseTemplate template).toOption.map (·.map Seg.shape)
  let template := fun (page : PageRoute) => ({ path := page.path : RouteBinding }).routerTemplate
  let pageRoutes := pages.map fun page =>
    match api.find? (fun r => r.method == .get && shape r.template == shape (template page)) with
    | some endpoint =>
      let pageSegments := (parseTemplate (template page)).toOption.getD []
      let negotiated : App := fun req => do
        let response ← if acceptsHtml req then
          page.handler { req with params := (matchSegs pageSegments req.path).getD req.params }
        else endpoint.handler req
        return response.addHeader "vary" "Accept"
      { endpoint with handler := negotiated }
    | none => Route.get (template page) page.handler
  let api := api.filter fun r => !(r.method == .get && pages.any (fun page => shape (template page) == shape r.template))
  api ++ pageRoutes

def NativeApp.service {s Profile} [IsSchema s] [LeanDb.Model.Entity Profile]
    (app : NativeApp s Profile) (context : Context s Profile) (dc : DbConns) (codecs : Contract.Http.Codecs)
    (publication : Application s) : Service :=
  let api := publication.routes dc context.fresh executePrepared (app.http context)
  routerService (withPages api (app.pages context)) publication.bodyFormat codecs

/-- Open the database and auth context, build the exact publication and run `k` with the
service. `serve` listens with it; tests drive it through the in-process HTTP transport. -/
def NativeApp.withService {s Profile} [IsSchema s] [LeanDb.Model.Entity Profile]
    (app : NativeApp s Profile) (config : AppConfig)
    (k : Context s Profile → Service → IO α) : IO α := do
    let cookies ← match Auth.CookieConfig.create
        (config.origin.getD s!"http://127.0.0.1:{config.port.toNat}") config.development with
      | .ok config => pure config
      | .error _ => throw (IO.userError "invalid app cookie origin")
    let codecs ← contractCodecs
    let dummyHash ← hashPassword (← Tokens.generate)
    let dc ← DbConns.open config.database (IsSchema.specs s) 2
    try
      let context : Context s Profile := {
        profile := app.profile
        store := app.store
        dc := some dc
        cookies := cookies
        fresh := clock config.clockFile
        dummyHash := dummyHash
        kdf := { active := ← Std.Mutex.new 0, runs := some (← Std.Mutex.new 0) } }
      match app.build context codecs with
      | .error errors =>
        throw (IO.userError s!"app publication assembly failed: {errors.toList.map fun error => (error.code, error.params)}")
      | .ok application => k context (app.service context dc codecs application)
    finally dc.close

/-- LeanDB's migration gate at startup: a covered schema change is applied (and
reported), an uncovered one refuses with the gate's message naming every
`Entity.field`, and nothing is opened. Returns the exit code on refusal. -/
def gateDatabase (s : Type) [IsSchema s] (migrations : List LeanDb.SchemaMigration)
    (config : AppConfig) : IO (Option UInt32) := do
  match ← LeanDb.Gate.ensure config.database (LeanDb.Gate.Target.ofSchema s) migrations with
  | .error (.migrate why) =>
    IO.eprintln why
    return some LeanDb.Gate.refusedExit
  | .error error =>
    IO.eprintln s!"open {config.database}: {error.message}"
    return some 1
  | .ok outcome =>
    if outcome matches .applied .. then
      IO.println outcome.render
      (← IO.getStdout).flush
    return none

private def withPostgresPool (url : String) (run : LeanDb.Postgres.Pool → IO A) : IO A := do
  let .ok pool ← LeanDb.Postgres.Pool.newFromUrl url
    | throw (IO.userError "could not open the PostgreSQL pool")
  try run pool finally pool.close

private def postgresGate (s : Type) [IsSchema s] (pool : LeanDb.Postgres.Pool)
    (migrations : List LeanDb.SchemaMigration) : IO Unit := do
  match ← pool.withConn (LeanDb.Postgres.Gate.apply (LeanDb.Gate.Target.ofSchema s) migrations) with
  | .error err => throw (IO.userError err.message)
  | .ok outcome => if outcome matches .applied .. then IO.println outcome.render

/-- An app executable over schema `s`: `LEANAPP_EMIT_CLIENT` emits the client;
`migrate --check` / `migrate` run LeanDB's `Gate.command?` (or, with a PostgreSQL URL, its
PostgreSQL gate); otherwise the startup gate, then `serve`, which serves on PostgreSQL when
`config.postgresUrl` is set. `LEANAPP_*` overrides apply to all of them. -/
def runApp (s : Type) [IsSchema s] (migrations : List LeanDb.SchemaMigration)
    (emit : System.FilePath → IO Unit) (serve : AppConfig → IO Unit)
    (args : List String) (config : AppConfig := {}) : IO UInt32 := do
  if let some path ← IO.getEnv "LEANAPP_EMIT_CLIENT" then
    emit path
    return 0
  let config ← configure config
  if let some url := config.postgresUrl then
    match args with
    | [] =>
      serve config
      return 0
    | ["migrate"] =>
      withPostgresPool url fun pool => postgresGate s pool migrations
      return 0
    | ["migrate", "--check"] => return ← withPostgresPool (A := UInt32) url fun pool => do
      match ← pool.withConn (LeanDb.Postgres.Gate.check (LeanDb.Gate.Target.ofSchema s) migrations) with
      | .error err =>
        IO.eprintln err.message
        return 1
      | .ok status =>
        IO.println status.render
        return if status matches .refused .. then LeanDb.Gate.refusedExit else 0
    | _ =>
      IO.eprintln "unsupported PostgreSQL app arguments"
      return 2
  if let some code ← LeanDb.Gate.command? config.database (LeanDb.Gate.Target.ofSchema s) migrations args then
    return code
  unless args.isEmpty do
    IO.eprintln s!"unsupported arguments {args}; expected none, `migrate --check` or `migrate`"
    return 2
  if let some code ← gateDatabase s migrations config then return code
  serve config
  return 0

/-! ## Apps with no accounts

`app% Name where api := api` serves a portable `Api` with no credential and no sessions:
`PublicApp` has no profile type and no auth storage, rather than empty ones. Its operations
take no actor; see `assemblePublicCommandAt` for presented credentials and Origin. -/

/-- An app with no accounts: the api's routes over schema `s`, and the schema's migrations. -/
structure PublicApp (s : Type) [IsSchema s] : Type 1 where
  build : Contract.Http.Codecs → Ontology.Validation (Application s)
  /-- The published operations with their routes, in api order. -/
  descriptions : List (LeanApi.Publication.PublicOperation × Contract.Http.ErrorStatus × RouteBinding)
  /-- Declared schema migrations (`migration%`), handed to LeanDB's startup gate. -/
  migrations : List LeanDb.SchemaMigration := []
  /-- Extra GET routes (LeanReact's pages and assets); see `PageRoute`. -/
  pages : List PageRoute := []
  /-- The host owns any shared listener supplied here. -/
  http : DbConns → HttpOptions := fun _ => {}
  /-- Entity revision names explicitly visible to all clients of this PostgreSQL app. -/
  postgresPublicEntities : List String := []
  /-- The progress schema of each operation that streams progress. -/
  progress : List (Contract.OperationId × Ontology.WireSchema) := []

def PublicApp.emitClient {s} [IsSchema s] (app : PublicApp s) (out : System.FilePath) : IO Unit :=
  emitRouteClient app.descriptions out (progress := app.progress)

private def PublicApp.withPostgresService {s} [IsSchema s] (app : PublicApp s)
    (config : AppConfig) (url : String) (codecs : Contract.Http.Codecs) (k : Service → IO A) : IO A :=
  withPostgresPool url fun pool => do
    let .ok publication := app.build codecs
      | throw (IO.userError "app publication assembly failed")
    unless publication.publications.all (·.postgres.isSome) do
      throw (IO.userError "an app route has no PostgreSQL interpreter")
    let revisions := postgresRevisions pool (← Tokens.generate)
    let serve := fun (invalidations : Option LeanApi.Http.InvalidationEvents) => do
      let .ok routes := publication.routesPostgres pool (clock config.clockFile) { revisions := some revisions, invalidations }
        | throw (IO.userError "an app route has no PostgreSQL interpreter")
      k (routerService (withPages routes app.pages) publication.bodyFormat codecs)
    postgresGate s pool app.migrations
    if app.postgresPublicEntities.isEmpty then return ← serve none
    let .ok feed ← pool.openInvalidationFeed
      | throw (IO.userError "could not open the PostgreSQL invalidation feed")
    try serve (some (postgresInvalidations feed app.postgresPublicEntities))
    finally feed.close

/-- Open the database, build the exact publication and run `k` with the service. -/
def PublicApp.withService {s} [IsSchema s] (app : PublicApp s) (config : AppConfig)
    (k : Service → IO α) : IO α := do
  let codecs ← contractCodecs
  if let some url := config.postgresUrl then return ← app.withPostgresService config url codecs k
  let dc ← DbConns.open config.database (IsSchema.specs s) 2
  try
    match app.build codecs with
    | .error errors =>
      throw (IO.userError s!"app publication assembly failed: {errors.toList.map fun error => (error.code, error.params)}")
    | .ok publication =>
      let api := publication.routes dc (clock config.clockFile) executePrepared (app.http dc)
      k (routerService (withPages api app.pages) publication.bodyFormat codecs)
  finally dc.close

/-! ## Apps with a gateway

`app% Name where authentication := gateway Viewer api := api` serves a portable `Api` whose users
sign in at a gateway: no credential, password or session table. The actor of each operation
(`Viewer`, `Option Viewer`) is built from the claims the gateway forwarded and the runtime
verified (`LeanApi.Native.Gateway`); the gateway's identity headers and shared secret are runtime
configuration (`GatewayConfig`, `LEANAPP_GATEWAY_SECRET`). -/

/-- An app whose users sign in at a gateway: the api's routes over schema `s`, their actor the
`ExternalPrincipal` type `Actor`, and the schema's migrations. -/
structure GatewayApp (s : Type) [IsSchema s] (Actor : Type) : Type 1 where
  build : GatewayConfig → Contract.Http.Codecs → Ontology.Validation (Application s)
  /-- The published operations with their routes, in api order. -/
  descriptions : List (LeanApi.Publication.PublicOperation × Contract.Http.ErrorStatus × RouteBinding)
  /-- Declared schema migrations (`migration%`), handed to LeanDB's startup gate. -/
  migrations : List LeanDb.SchemaMigration := []
  /-- Extra GET routes (LeanReact's pages and assets); see `PageRoute`. -/
  pages : List PageRoute := []
  /-- The host owns any shared listener supplied here. -/
  http : DbConns → HttpOptions := fun _ => {}
  /-- The progress schema of each operation that streams progress. -/
  progress : List (Contract.OperationId × Ontology.WireSchema) := []

def GatewayApp.emitClient {s A} [IsSchema s] (app : GatewayApp s A) (out : System.FilePath) : IO Unit :=
  emitRouteClient app.descriptions out (progress := app.progress)

/-- Open the SQLite database, build the exact publication for `gateway` and run `k` with the
service (`GatewayApp.withPostgres` serves it on PostgreSQL). -/
def GatewayApp.withService {s A} [IsSchema s] (app : GatewayApp s A) (config : AppConfig)
    (gateway : GatewayConfig) (k : Service → IO α) : IO α := do
  let codecs ← contractCodecs
  let dc ← DbConns.open config.database (IsSchema.specs s) 2
  try
    match app.build gateway codecs with
    | .error errors =>
      throw (IO.userError s!"app publication assembly failed: {errors.toList.map fun error => (error.code, error.params)}")
    | .ok publication =>
      let api := publication.routes dc (clock config.clockFile) executePrepared (app.http dc)
      k (routerService (withPages api app.pages) publication.bodyFormat codecs)
  finally dc.close

/-! ## `app%` -/

open Lean Elab Command Meta

/-- `name := Entity.addField field (fill := v)` declares the migration (through LeanDB's
`migration%`) once `app%` has derived the native schema it needs; a bare name refers to a
`LeanDb.SchemaMigration` declared elsewhere. -/
syntax appMigration := ident (" := " term)?
syntax appMigrations := &"migrations" ":=" "[" appMigration,* "]"

/-- One endpoint of a portable `Api` declaration. -/
structure ApiEntry where
  method : String
  template : String
  /-- The published operation constant `f.operation`. -/
  operation : Lean.Name
  /-- The endpoint constant the api lists (`api.f`, or `api.f.endpoint` for a templated path). -/
  constant : Lean.Name
  /-- The audience it declares (`publish`/`post`/`get <audience>`), if any. -/
  audience : Option LeanApi.Core.Audience := none

/-- The endpoints of a portable `Api` declaration, in order, with their audiences. -/
def apiEntries (apiName : Lean.Name) : CommandElabM (Array ApiEntry) := do
  let some value := (← getConstInfo apiName).value? | throwError "{apiName} has no definition"
  let env ← getEnv
  let mut result := #[]
  for constant in value.getUsedConstants do
    let some info := env.find? constant | continue
    unless info.type.getAppFn.isConstOf ``LeanApi.Core.Endpoint do continue
    let some body := info.value? | throwError "{constant} has no definition"
    -- `Endpoint.withAudience audience cache route`: an entry with an audience.
    let (body, audience) := if body.isAppOfArity ``LeanApi.Core.Endpoint.withAudience 6 then
        let audience := match body.getAppArgs[3]!.constName? with
          | some (.str _ "public") => some LeanApi.Core.Audience.public
          | some (.str _ "authenticated") => some .authenticated
          | some (.str _ "ownerOnly") => some .ownerOnly
          | _ => none
        (body.appArg!, audience)
      else (body, none)
    let method ← match body.getAppFn.constName? with
      | some ``LeanApi.Core.Endpoint.post => pure "post"
      | some ``LeanApi.Core.Endpoint.get => pure "get"
      | some ``LeanApi.Core.Endpoint.getQuery => pure "getQuery"
      | _ => throwError "{constant} is not an endpoint of a published operation"
    let some template := body.getAppArgs.findSome? fun | .lit (.strVal path) => some path | _ => none
      | throwError "{constant}: no literal path"
    let some operation := body.getAppArgs.findSome? fun arg => match arg.getAppFn with
        | .const name _ => if name.getString! == "operation" then some name else none
        | _ => none
      | throwError "{constant}: no published operation"
    result := result.push { method, template, operation, constant, audience }
  return result

/-- The endpoints of a portable `Api` declaration, in order: method, path template and the
published operation constant `f.operation`. -/
def apiEndpoints (apiName : Lean.Name) : CommandElabM (Array (String × String × Lean.Name)) := do
  return (← apiEntries apiName).map fun entry => (entry.method, entry.template, entry.operation)

/-- The `migrations := […]` entries, as rooted `LeanDb.SchemaMigration` terms. Migrations need
the native entities, so an inline one is declared here, after the schema, under the app's
name, and recorded by LeanDB under its own short name. -/
def declareMigrations (appName : Lean.Name) (migrationTerms : Array Syntax) :
    CommandElabM (Array Term) := do
  let rootIdent := LeanApi.Core.Declarations.rootIdent
  let withRootNamespace := LeanApi.Core.Declarations.withRootNamespace
  let mut migrations : Array Term := #[]
  for migration in migrationTerms do
    let migrationName := migration[0].getId
    if migration[1].getNumArgs == 2 then
      let body : Term := ⟨migration[1][1]⟩
      let migId := mkIdent migrationName
      withRootNamespace appName <|
        withRef migration <|
          elabCommand (← `(migration% $migId:ident := $body:term))
      migrations := migrations.push (rootIdent (appName ++ migrationName))
    else
      let resolved ← resolveGlobalConstNoOverload (TSyntax.mk (ks := `ident) migration[0])
      unless (← getConstInfo resolved).type.isConstOf ``LeanDb.SchemaMigration do
        throwErrorAt migration "{resolved} is not a migration (LeanDb.SchemaMigration)"
      migrations := migrations.push (rootIdent resolved)
  return migrations

/-- What an app with accounts authenticates with: its profile entity and the credential
entity the domain declared (`credential C.profile C.hash`). -/
structure Accounts where
  profile : Lean.Name
  credential : Lean.Name

/-- `entity` is a domain entity of the api namespace `domain`: every name between `domain` and
`entity` is a type, so the entity is declared in the namespace or nested under one of its types,
as a part of a concept (`Domain.Organization.Membership`, `Domain.AgentRun.Attempt.Lease`). An
entity in another namespace is not, even one inside `domain` (`Domain.V1.Organization`, when
`Domain.V1` is a namespace and not a type). For an api at the root namespace this keeps the
entities of every namespace out (`CounterV1.Counter`), as a plain prefix test would not. A
storage partition's namespace (LeanDB `partition% Evidence as "evidence"`) counts as part of
the domain: `Domain.Evidence.Measurement` is stored, in its partition's tables. -/
def isDomainEntity (env : Lean.Environment) (domain entity : Lean.Name) : Bool :=
  partOfDomain entity.getPrefix
where
  /-- `name` is `domain`, or a type (or partition namespace) whose enclosing names up to
  `domain` are all types or partitions. -/
  partOfDomain : Lean.Name → Bool
    | .anonymous => domain.isAnonymous
    | name@(.str enclosing _) | name@(.num enclosing _) =>
      name == domain || ((env.find? name matches some (.inductInfo _)) &&
        partOfDomain enclosing) ||
        ((LeanDb.Model.Deriving.partitionDeclarations.getState env).any (·.namespace == name) &&
          partOfDomain enclosing)

/-- Declare the native app `appName` for the portable `Api` constant `api`: the native schema
(the domain entities of the api's namespace, plus the session table with accounts), the
migrations, and `appName : NativeApp …` (with accounts), `appName : GatewayApp …` (with
`gateway`: the `ExternalPrincipal` type the gateway's verified claims build) or
`appName : PublicApp …` (neither). An entity is stored when every name between the api's
namespace and the entity is a type (`isDomainEntity`): the entities declared in the namespace,
and their parts nested under them. Every `app%` form runs this; LeanReact's full-stack form runs
it too, then sets `pages`.

Audiences (`publish`/`post`/`get <audience>`) are checked here: `.authenticated` and
`.ownerOnly` need an app that authenticates, and a `.public` read is served with the cache
policy its entry declared (`.publicETag` for a view by default). -/
def declareApiApp (appName api : Lean.Name) (accounts : Option Accounts) (migrationTerms : Array Syntax)
    (apiRef : Syntax) (gateway : Option Lean.Name := none) : CommandElabM Unit := do
  let rootIdent := LeanApi.Core.Declarations.rootIdent
  let delabTerm := LeanApi.Core.Declarations.delabTerm
  let withRootNamespace := LeanApi.Core.Declarations.withRootNamespace
  let base := rootIdent appName
  let schemaName := appName ++ `Database
  let schema := rootIdent schemaName
  let domain := api.getPrefix
  let place := if domain.isAnonymous then "the root namespace" else s!"namespace {domain}"
  let env ← getEnv
  let entities := (LeanDb.Model.Deriving.entityDeclarations.getState env).filter
    (fun entry => isDomainEntity env domain entry.name)
  if entities.isEmpty then throwErrorAt apiRef "{api}: {place} declares no entities to store"
  if let some accounts := accounts then
    unless entities.any (·.name == accounts.credential) do
      throwErrorAt apiRef "{accounts.credential} is not an entity of {place}"
    unless entities.any (·.name == accounts.profile) do
      throwErrorAt apiRef "{accounts.profile} is not an entity of {place}"
  -- The schema: the domain's entities, and the app's session table when it has accounts. It is
  -- derived inside the app's namespace, so the instances it generates are named after the app
  -- and two apps' modules can be imported together.
  let sessionName := appName ++ `Session
  let sessionId := rootIdent sessionName
  let entityIdents : Array Ident := entities.map (fun entry => rootIdent entry.name)
  let schemaIdents : Array Ident :=
    if accounts.isSome then entityIdents.push sessionId else entityIdents
  withRootNamespace appName do
    if let some accounts := accounts then
      let profileId := rootIdent accounts.profile
      elabCommand (← `(native_session_entity% $sessionId for $profileId))
    let dbIdent := mkIdent `Database
    elabCommand (← `(native_schema% $dbIdent:ident := $schemaIdents,*))
    if let some accounts := accounts then
      let profileId := rootIdent accounts.profile
      let credId := rootIdent accounts.credential
      elabCommand (← `(native_credential_storage% $schema for $profileId using $credId session $sessionId))
  let migrations ← declareMigrations appName migrationTerms
  -- One publication per endpoint.
  let mut entries : Array (Lean.Name × Term × Term) := #[]
  for entry in ← withRef apiRef (apiEntries api) do
    let (method, template, operation) := (entry.method, entry.template, entry.operation)
    discard <| withRef apiRef (liftTermElabM (checkRoute method template operation))
    if entries.any (·.1 == operation) then
      throwErrorAt apiRef "{operation.getPrefix} is already routed; an operation has one route"
    let function := operation.getPrefix
    unless operation.getString! == "operation" && (← getEnv).contains (function ++ `Actor) do
      throwErrorAt apiRef "{function}: expected an operation of the api (`post \"/path\" f`)"
    let info ← getConstInfo operation
    let kind ← liftTermElabM <| whnf (info.type.getArg! 0)
    let query := kind.isConstOf ``Contract.OperationKind.query
    let methodIdent := mkIdent (.mkSimple method)
    let templateLit : Syntax.StrLit := quote template
    let opIdent := rootIdent operation
    let binding ← `(route_binding% $methodIdent $templateLit $opIdent)
    let reqInferIdent := rootIdent (function ++ `Requirements ++ `infer)
    -- Operations with no storage requests leave the resource argument unconstrained.
    let requirements ← `(($reqInferIdent (resources := LeanApi.Native.resources $schema)))
    -- The actor family `f.Actor`, read off the operation.
    let actor ← liftTermElabM do
      let family ← whnf (mkConst (function ++ `Actor))
      lambdaTelescope family fun _ body => do
        if body.isConstOf ``Unit then return none
        let actorTerm ← delabTerm body
        return some (body.isAppOfArity ``Option 1, actorTerm, ← ppExpr body, body)
    -- `.authenticated` and `.ownerOnly` serve a signed-in caller: the app must authenticate.
    if let some audience := entry.audience then
      if audience != .public && accounts.isNone && gateway.isNone then
        throwErrorAt apiRef "\"{template}\" is published {audience.name} by {api}, but app% {appName} has no \
          `authentication :=`, so no caller is ever signed in. Add `authentication := gateway A` \
          (an `ExternalPrincipal` A) or `authentication := P with C`."
    -- Every capability the operation calls (`f.uses`) runs through its `ExternalImpl`, bound here
    -- by the capability's identity (`ExternalBinding.of`); a missing implementation is an error.
    let uses := ((LeanApi.Core.Publish.publishedInfo? (← getEnv) function).map (·.uses)).getD #[]
    let mut bindingTerms : Array Term := #[]
    for capability in uses do
      let implemented ← liftTermElabM do
        try
          -- `ExternalImpl C [ExternalCap C]`: the capability's own instance fills the hole.
          let goal ← mkAppOptM ``LeanApi.Native.ExternalImpl #[some (mkConst capability), none]
          return (← synthInstance? goal).isSome
        catch _ => return false
      unless implemented do
        throwErrorAt apiRef "app% {appName}: `{function}` calls `External.run {capability}` (uses := [{capability}]), \
          but no `ExternalImpl {capability}` instance is in scope. The runtime runs external work only through \
          its implementation: declare `instance : LeanApi.Native.ExternalImpl {capability} where run request progress := …` \
          (in the implementation, never in the spec) before `app% {appName}`."
      -- Its progress codec, at the progress type reduced through the instance (`SimStage`, not
      -- `ExternalCap.Progress SimEngine`, which instance search does not unfold); publication
      -- checked that it has one.
      let progressType ← liftTermElabM do
        LeanApi.Core.Declarations.delabTerm (← whnf (← mkAppOptM ``LeanApi.Core.ExternalCap.Progress
          #[some (mkConst capability), none]))
      bindingTerms := bindingTerms.push (← `(LeanApi.Native.ExternalBinding.of $(rootIdent capability)
        (progress := inferInstanceAs (Ontology.Wire $progressType))))
    let externals ← `(([$bindingTerms,*] : List LeanApi.Native.ExternalBinding))
    -- A `.public` read is served with the cache policy its entry declared.
    let cache ← if entry.audience == some .public && query then
        some <$> `(({ policy := ($(rootIdent entry.constant)).cache } : LeanApi.Core.QueryCache $opIdent))
      else pure none
    let publicQuery (fn : Lean.Name) (prefixArgs : Array Term) : CommandElabM Term := do
      let fnIdent := rootIdent fn
      match cache with
      | some cache => `($fnIdent $prefixArgs* $binding $opIdent $requirements (cache := $cache))
      | none => `($fnIdent $prefixArgs* $binding $opIdent $requirements)
    -- Quoted, so they carry the macro scopes of the `build` binders below.
    let codecsIdent : Term ← `(codecs)
    let contextIdent : Term ← `(context)
    let gatewayIdent : Term ← `(gateway)
    let publish ← match gateway, accounts, actor with
      | some _, _, none =>
        if query then publicQuery ``LeanApi.Native.assemblePublicQueryAt #[codecsIdent]
        else `(LeanApi.Native.assemblePublicCommandAt $codecsIdent $binding $opIdent $requirements $externals)
      | some gatewayType, _, some (optional, actorTerm, shown, actorType) =>
        -- The actor is the gateway's principal (or `Option` of it), built from verified claims.
        let isGatewayActor ← liftTermElabM do
          let inner := if actorType.isAppOfArity ``Option 1 then actorType.appArg! else actorType
          isDefEq inner (mkConst gatewayType)
        unless isGatewayActor do
          throwErrorAt apiRef "{function} takes an actor ({shown}), but app% {appName} authenticates with \
            `gateway {gatewayType}`: its operations take `{gatewayType}` or `Option {gatewayType}`"
        let principal := rootIdent gatewayType
        let resolve ← if optional then `(LeanApi.Native.gatewayOptionalActor $principal $gatewayIdent)
          else `(LeanApi.Native.gatewayActor $principal $gatewayIdent)
        if query then
          `(LeanApi.Native.gatewayQueryAt (Actor := fun _ => $actorTerm) $resolve $codecsIdent $binding $opIdent $requirements)
        else
          `(LeanApi.Native.gatewayCommandAt (Actor := fun _ => $actorTerm) $resolve $codecsIdent $binding $opIdent $requirements $externals)
      | none, none, none =>
        if query then publicQuery ``LeanApi.Native.assemblePublicQueryAt #[codecsIdent]
        else `(LeanApi.Native.assemblePublicCommandAt $codecsIdent $binding $opIdent $requirements $externals)
      | none, none, some (_, _, shown, _) =>
        -- No accounts, no actor: an operation that needs a signed-in user cannot be served.
        throwErrorAt apiRef "{function} takes an actor ({shown}), but app% {appName} has no accounts, \
          so its operations must take none. Serve this api with a credential instead: declare \
          `credential C.profile C.hash` and add `authentication := P with C`."
      | none, some accounts, actor =>
        -- The Principal dictionaries are passed by name: their profile index is a class
        -- projection that instance search does not unfold.
        let fn := rootIdent (if query then ``LeanApi.Native.assembleQueryAt else ``LeanApi.Native.assembleCommandAt)
        match actor with
        | none =>
          if query then
            publicQuery ``LeanApi.Native.assembleAnonymousQueryAt #[contextIdent, codecsIdent]
          else
            `($fn (Actor := fun _ => Unit) context codecs $binding $opIdent $requirements $externals)
        | some (optional, actorTerm, shown, actorType) =>
          -- Sessions build `Principal` actors; a gateway principal needs `authentication := gateway`.
          let isSessionActor ← liftTermElabM do
            let inner := if actorType.isAppOfArity ``Option 1 then actorType.appArg! else actorType
            return (← synthInstance? (mkApp (mkConst ``LeanApi.Core.Principal) inner)).isSome
          unless isSessionActor do
            throwErrorAt apiRef "{function} takes the gateway actor {shown}, but app% {appName} \
              authenticates with sessions (`authentication := P with C`); serve it with \
              `authentication := gateway A`"
          let helper := rootIdent (if optional then ``LeanApi.Native.optionalPrincipalActor else ``LeanApi.Native.principalActor)
          let profileId := rootIdent accounts.profile
          if query then
            `($fn (Actor := fun _ => $actorTerm) (actorContext := $helper (P := $profileId) inferInstance rfl) context codecs $binding $opIdent $requirements)
          else
            `($fn (Actor := fun _ => $actorTerm) (actorContext := $helper (P := $profileId) inferInstance rfl) context codecs $binding $opIdent $requirements $externals)
    let publish ← `(LeanApi.Native.Published.withOperationMetadata $opIdent $publish)
    entries := entries.push (operation, binding, publish)
  let descTerms : Array Term ← entries.mapM fun (operation, binding, _) => do
    let opId := rootIdent operation
    `(LeanApi.Native.describeAt $binding $opId)
  let pubTerms : Array Term := entries.map (·.2.2)
  let publications ← `([$pubTerms,*])
  let descriptions ← `([$descTerms,*])
  let progressTerms : Array Term ← entries.mapM fun (operation, _, _) => do
    `(LeanApi.Native.progressOf $(rootIdent operation))
  let progress ← `(([$progressTerms,*]).filterMap id)
  let migrationList ← `([$migrations,*])
  let noAccounts : CommandElabM Term := do
    let terms : Array Term ← entries.mapM fun (operation, _, _) => do
      let opId := rootIdent operation
      `(LeanApi.Native.requireNoAccounts $opId)
    `(([$terms,*] : List (Ontology.Validation Unit)))
  if let some gatewayType := gateway then
    let principal := rootIdent gatewayType
    elabCommand (← `(def $base : LeanApi.Native.GatewayApp $schema $principal := {
      build := fun gateway codecs => ($(← noAccounts)).forM id |>.bind fun _ =>
        LeanApi.Native.Application.create $publications
      descriptions := $descriptions
      progress := $progress
      migrations := $migrationList }))
    return
  match accounts with
  | some accounts =>
    let profileId := rootIdent accounts.profile
    let authTerms : Array Term ← entries.mapM fun (operation, _, _) => do
      let opId := rootIdent operation
      `((if ($opId).metadata.establishesSession then some ($opId).contract.identity else none))
    let authOperations ← `(([$authTerms,*]).filterMap id)
    elabCommand (← `(def $base : LeanApi.Native.NativeApp $schema $profileId := {
      profile := LeanDb.Native.HasEntityStorage.storage
      store := LeanApi.Native.Auth.HasStorage.storage
      build := fun context codecs => LeanApi.Native.Application.create $publications
      descriptions := $descriptions
      authOperations := $authOperations
      progress := $progress
      migrations := $migrationList }))
  | none =>
    elabCommand (← `(def $base : LeanApi.Native.PublicApp $schema := {
      build := fun codecs => ($(← noAccounts)).forM id |>.bind fun _ =>
        LeanApi.Native.Application.create $publications
      descriptions := $descriptions
      progress := $progress
      migrations := $migrationList }))

/-- `app% Name where api := api`: serve a portable `Api` with no accounts. The schema is the
domain entities of the api's namespace (the root namespace for a root `api`): an entity is stored
when every name between that namespace and the entity is a type, so `Order.Line` nested under the
entity `Order` is stored and an entity in another namespace (`V1.Order`) is not. There is no
credential or session table. Every operation must take no actor: one that needs a signed-in
user (`SignedIn`, `Option SignedIn`) is an error here. -/
syntax (name := publicApp) "app% " ident " where " &"api" ":=" ident (appMigrations)? : command

/-- `app% Name where authentication := P with C api := api`: serve a portable `Api` with
accounts. `C` is the credential entity the domain declared with `credential C.profile C.hash`
(`P` its profile entity); the sessions are a library-owned table. -/
syntax (name := accountsApp) "app% " ident " where " &"authentication" ":=" ident " with " ident
  &"api" ":=" ident (appMigrations)? : command

/-- `app% Name where authentication := gateway A api := api`: serve a portable `Api` whose users
sign in at a gateway (an identity provider at the edge). `A` is the app's `ExternalPrincipal`
type (`deriving ExternalPrincipal`), built from the claims the gateway verified
(`LeanApi.Native.Gateway`); there is no credential or session table. Operations take `A`,
`Option A` or no actor. -/
syntax (name := gatewayApp) "app% " ident " where " &"authentication" ":=" &"gateway" ident
  &"api" ":=" ident (appMigrations)? : command

@[command_elab gatewayApp]
def elabGatewayApp : CommandElab := fun stx => withRef stx do
  let principal ← resolveGlobalConstNoOverload (TSyntax.mk (ks := `ident) stx[6])
  let isPrincipal ← liftTermElabM do
    return (← synthInstance? (mkApp (mkConst ``LeanApi.Core.ExternalPrincipal) (mkConst principal))).isSome
  unless isPrincipal do
    throwErrorAt stx[6] "{principal} is not a gateway principal; declare it with `deriving ExternalPrincipal` (a `private mk ::` structure with `subject : Subject`)"
  let api ← resolveGlobalConstNoOverload (TSyntax.mk (ks := `ident) stx[9])
  declareApiApp ((← getCurrNamespace) ++ stx[1].getId) api none
    ((stx[10].getOptional?.map (·[3].getSepArgs)).getD #[]) stx[9] (gateway := some principal)

@[command_elab publicApp]
def elabPublicApp : CommandElab := fun stx => withRef stx do
  let api ← resolveGlobalConstNoOverload (TSyntax.mk (ks := `ident) stx[5])
  declareApiApp ((← getCurrNamespace) ++ stx[1].getId) api none
    ((stx[6].getOptional?.map (·[3].getSepArgs)).getD #[]) stx[5]

@[command_elab accountsApp]
def elabAccountsApp : CommandElab := fun stx => withRef stx do
  let profile ← resolveGlobalConstNoOverload (TSyntax.mk (ks := `ident) stx[5])
  let credential ← resolveGlobalConstNoOverload (TSyntax.mk (ks := `ident) stx[7])
  unless (← getEnv).contains (credential ++ `credentialLink) do
    throwErrorAt stx[7] "{credential} is not a declared credential; declare `credential {credential}.<profile field> {credential}.<hash field>`"
  let api ← resolveGlobalConstNoOverload (TSyntax.mk (ks := `ident) stx[10])
  declareApiApp ((← getCurrNamespace) ++ stx[1].getId) api (some { profile, credential })
    ((stx[11].getOptional?.map (·[3].getSepArgs)).getD #[]) stx[10]

end LeanApi.Native
