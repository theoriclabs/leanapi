import LeanApi.Native.App

/-! # Serving an app on PostgreSQL

`app%` publications carry a PostgreSQL endpoint next to their SQLite program
(`LeanApi.Native.Runtime`), for every kind of app: with accounts (`NativeApp`), with a gateway
(`GatewayApp`) and with neither (`PublicApp`). This module serves them:

```lean
def main (args : List String) : IO UInt32 :=
  server.mainPostgres args (postgres := { tables := server.Database.partitionSchemas,
                                          readOnly := ["reference"] })
```

With `LEANAPP_POSTGRES_URL` (or `--postgres-url`) set, `main` and `mainPostgres` serve on
PostgreSQL (`migrate --check` / `migrate` run LeanDB's PostgreSQL gate; for a partitioned schema
`migrate` verifies each partition, and `migrate --check` is refused); without it, they serve on
SQLite. `main` uses the default `PostgresConfig`; `mainPostgres` takes the app's (its partitions,
read-only URL and observable entities). A PostgreSQL app opens no SQLite handle: its `Context`
has no `dc`. In order, a PostgreSQL server:

1. **Verifies every schema at startup** (`PostgresServer.verify`). An unpartitioned model
   schema goes through LeanDB's migration gate in the server's schema. A partitioned one
   (`partition%`) is verified partition by partition, each in its own PostgreSQL schema
   (`reference.*`, `app.*`), read-only partitions first since the others reference them;
   a `.readOnly` partition can be verified through its own read-only pool (`readOnlyUrl`, a
   role with `USAGE`/`SELECT` only), which never creates or alters it.
2. **Serves** one pool bound to the server's schema, with every partition schema on its
   `search_path`; entity revisions (`postgresRevisions`) give conditional GETs their ETags, and
   one `LISTEN` feed (`postgresInvalidations`) serves `/_lean/events`.
3. **Shuts down gracefully**: after the transport has drained, it waits for the SSE pool's
   producers, closes the invalidation feed, waits (at most `drainTimeoutMs`) for checked-out
   connections, then closes the pool. -/
namespace LeanApi.Native
open LeanApi LeanDb LeanDb.Model

/-- How an app's model schema maps onto PostgreSQL. -/
structure PostgresConfig where
  /-- The PostgreSQL schema of the unpartitioned tables, the entity revision registry and the
  invalidation channel. `none`: the first writable partition's schema when the model is
  partitioned, else the connection's own (`search_path`). -/
  schema : Option String := none
  /-- Each partitioned table and its PostgreSQL schema: the `partitionSchemas` that
  `native_schema%` generates (`App.Database.partitionSchemas`). Empty: not partitioned. -/
  tables : List (String × String) := []
  /-- The `.readOnly` partitions (`partition% X as "name" (published := .readOnly)`): verified,
  never written by the published api. -/
  readOnly : List String := []
  /-- A connection URL for the read-only partitions (a role with `USAGE`/`SELECT` on them).
  With it, they are verified through a read-only pool that cannot create or alter them; without
  it, through the server's own role, which creates a missing one. -/
  readOnlyUrl : Option String := none
  maxConnections : Nat := 10
  /-- Entity revisions every client may observe on `/_lean/events`. -/
  publicEntities : List String := []
  /-- Entity revisions a signed-in client (a live session) may also observe. -/
  authenticatedEntities : List String := []
  /-- Longest wait for checked-out connections and streams at shutdown. -/
  drainTimeoutMs : Nat := 10000

namespace PostgresConfig

/-- The partitions' PostgreSQL schemas, in first-appearance order. -/
def partitions (config : PostgresConfig) : List String :=
  (config.tables.map (·.2)).eraseDups

def writablePartitions (config : PostgresConfig) : List String :=
  config.partitions.filter (!config.readOnly.contains ·)

def readOnlyPartitions (config : PostgresConfig) : List String :=
  config.partitions.filter (config.readOnly.contains ·)

/-- The server's own schema: see `schema`. -/
def primarySchema (config : PostgresConfig) : Option String :=
  config.schema <|> config.writablePartitions.head? <|> config.partitions.head?

/-- The serving `search_path` after the server's schema: the other partitions, writable first. -/
def searchTail (config : PostgresConfig) : Except Postgres.PgError (Option String) := do
  let others := (config.writablePartitions ++ config.readOnlyPartitions).filter
    (some · != config.primarySchema)
  if others.isEmpty then return none
  let quoted ← others.mapM (Postgres.quoteIdentChecked "partition")
  return some (", ".intercalate quoted)

/-- The pool configuration that serves requests. -/
def servingPool (config : PostgresConfig) (url : String) : Except Postgres.PgError Postgres.PoolConfig := do
  let pool ← Postgres.PoolConfig.ofUrl url config.maxConnections
  match config.primarySchema with
  | none => return pool
  | some schema =>
    let tail ← config.searchTail
    return { pool with conn := { pool.conn with schema := some schema, searchPath := tail.orElse fun _ => some " " } }

end PostgresConfig

private def expectPg (what : String) (result : Except Postgres.PgError α) : IO α :=
  match result with
  | .ok value => pure value
  | .error err => throw (IO.userError s!"{what}: {err.message}")

private def withPool (config : Postgres.PoolConfig) (run : Postgres.Pool → IO α) : IO α := do
  let pool ← expectPg "could not open the PostgreSQL pool" (← Postgres.Pool.new config)
  try run pool finally pool.close

/-- Wait (at most `timeoutMs`) until no connection is checked out of `pool`, then close it.
True when the pool was idle in time. -/
def drainPostgresPool (pool : Postgres.Pool) (timeoutMs : Nat) : IO Bool := do
  let deadline := (← IO.monoMsNow) + timeoutMs
  let mut idle := false
  repeat
    let (_, active) ← pool.stats
    if active == 0 then
      idle := true
      break
    if (← IO.monoMsNow) ≥ deadline then break
    IO.sleep 10
  pool.close
  return idle

/-- A running PostgreSQL backend for one app: the serving pool, entity revisions, and the
invalidation feed when any entity is observable. -/
structure PostgresServer where
  pool : Postgres.Pool
  revisions : LeanApi.Http.RevisionSource
  feed : Option LeanDb.Model.InvalidationFeed := none
  config : PostgresConfig

namespace PostgresServer

/-- The startup gate. Unpartitioned: LeanDB's PostgreSQL migration gate in the server's schema
(a covered change is applied and reported; anything else refuses). Partitioned: each
partition in its own PostgreSQL schema, read-only partitions first, then the unpartitioned
tables in the server's schema; a partitioned schema declares no migrations yet. -/
def verify (s : Type) [IsSchema s] (url : String) (config : PostgresConfig)
    (migrations : List LeanDb.SchemaMigration := []) : IO Unit := do
  let base ← expectPg "invalid PostgreSQL configuration" (config.servingPool url)
  if config.tables.isEmpty then
    withPool { base with maxConnections := 1 } fun pool => do
      let outcome ← expectPg "PostgreSQL schema gate" (← pool.withConn
        (Postgres.Gate.apply (LeanDb.Gate.Target.ofSchema s) migrations))
      if outcome matches .applied .. then IO.println outcome.render
    return
  unless migrations.isEmpty do
    throw (IO.userError "migrations of a partitioned schema are not supported on PostgreSQL; verify each partition")
  let specs := IsSchema.specs s
  let readOnlyBase ← match config.readOnlyUrl with
    | some readOnlyUrl => expectPg "invalid read-only PostgreSQL URL" (Postgres.PoolConfig.ofUrl readOnlyUrl 1)
    | none => pure { base with maxConnections := 1 }
  for partition in config.readOnlyPartitions ++ config.writablePartitions do
    let readOnly := config.readOnly.contains partition && config.readOnlyUrl.isSome
    let source := if config.readOnly.contains partition then readOnlyBase else base
    let conn := { source.conn with schema := some partition, searchPath := some " ", readOnly,
                                   createSchema := !readOnly }
    withPool { source with conn, maxConnections := 1 } fun pool => do
      expectPg s!"PostgreSQL partition {partition}" (← pool.withConn
        (Postgres.verifyPartition specs config.tables (some partition)))
  -- The unpartitioned tables (and the server's revision registry) in the server's schema.
  let (group, _) := Postgres.Schema.partitionSpecs specs config.tables none
  let primaryIsPartition := config.primarySchema.any (config.partitions.contains ·)
  if !group.isEmpty && primaryIsPartition then
    throw (IO.userError "unpartitioned tables need a server schema that is not a partition (`PostgresConfig.schema`)")
  unless primaryIsPartition do
    withPool { base with maxConnections := 1 } fun pool => do
      expectPg "PostgreSQL schema" (← pool.withConn (Postgres.verifyPartition specs config.tables none))

/-- Open the serving pool (after `verify`) and, when `observe` is non-empty, its feed. -/
def «open» (url : String) (config : PostgresConfig) (observe : Bool) : IO PostgresServer := do
  let poolConfig ← expectPg "invalid PostgreSQL configuration" (config.servingPool url)
  let pool ← expectPg "could not open the PostgreSQL pool" (← Postgres.Pool.new poolConfig)
  try
    let revisions := postgresRevisions pool (← Tokens.generate)
    if !observe then return { pool, revisions, config }
    let feed ← expectPg "could not open the PostgreSQL invalidation feed" (← pool.openInvalidationFeed)
    return { pool, revisions, feed := some feed, config }
  catch error =>
    pool.close
    throw error

/-- Graceful close: the feed, then the pool once its checked-out connections are back (at most
`drainTimeoutMs`). True when the pool drained in time. -/
def close (server : PostgresServer) : IO Bool := do
  if let some feed := server.feed then feed.close
  drainPostgresPool server.pool server.config.drainTimeoutMs

end PostgresServer

private def postgresUrl (config : AppConfig) : IO String :=
  match config.postgresUrl with
  | some url => pure url
  | none => throw (IO.userError "no PostgreSQL URL (set LEANAPP_POSTGRES_URL or --postgres-url)")

private def contractCodecs : IO Contract.Http.Codecs :=
  match Contract.Http.codecs with
  | .ok codecs => pure codecs
  | .error _ => throw (IO.userError "contract codec assembly failed")

/-- Every publication must have a PostgreSQL endpoint before anything is served. -/
private def postgresRoutes {s} [IsSchema s] (publication : Application s) (server : PostgresServer)
    (fresh : IO Env) (invalidations : Option LeanApi.Http.InvalidationEvents) : IO (List Route) :=
  match publication.routesPostgres server.pool fresh { revisions := some server.revisions, invalidations } with
  | .ok routes => pure routes
  | .error errors => throw (IO.userError
      s!"an app route has no PostgreSQL interpreter: {errors.toList.map fun error => (error.code, error.params)}")

/-- The SSE producers have finished (or the drain timed out). -/
private def logDrained (complete : Bool) : IO Unit := do
  IO.eprintln (Lean.Json.mkObj [("event", .str "leanapi.sse.drained"), ("complete", .bool complete)]).compress

/-- Logged only when the pool still had checked-out connections at its drain deadline. -/
private def logPoolDrained (complete : Bool) : IO Unit := do
  unless complete do
    IO.eprintln (Lean.Json.mkObj [("event", .str "leanapi.postgres.drained"), ("complete", .bool false)]).compress

/-- Serve on SQLite until SIGTERM/SIGINT, then drain: the transport, the request pool, then the
SSE producers (streams and commands still making an external call), as on PostgreSQL. -/
def serveSqlite (service : Service) (config : AppConfig) (drainTimeoutMs : Nat := 10000) : IO Unit := do
  LeanApi.serve service { host := config.host, port := config.port, drainTimeoutMs }
  logDrained (← LeanApi.Http.sseStreams.drain drainTimeoutMs (stopAdmitting := false))

/-- `migrate` / `migrate --check` of a partitioned schema on PostgreSQL (LeanDB's migration gate
is not partition-aware): `migrate` runs the startup verification of every partition;
`migrate --check` is refused rather than checking the wrong schema. `none`: not handled here. -/
def partitionedMigrate? (s : Type) [IsSchema s] (config : AppConfig) (postgres : PostgresConfig)
    (migrations : List LeanDb.SchemaMigration) (args : List String) : IO (Option UInt32) := do
  let config ← configure config
  let some url := config.postgresUrl | return none
  if postgres.tables.isEmpty then return none
  match args with
  | ["migrate"] =>
    try
      PostgresServer.verify s url postgres migrations
      IO.println s!"verified partitions {postgres.partitions}"
      return some 0
    catch error =>
      IO.eprintln (toString error)
      return some 1
  | ["migrate", "--check"] =>
    IO.eprintln "migrate --check is not available for a partitioned schema on PostgreSQL; `migrate` verifies each partition"
    return some 2
  | _ => return none

/-! ## Apps with accounts -/

/-- Verify the schemas, open the pool, build the exact publication over a `Context` whose
session storage is answered by PostgreSQL (and which has no SQLite connections), and run `k`
with the service; then close gracefully. Tests drive the service in process; `servePostgres`
listens with it. -/
def NativeApp.withPostgres {s Profile} [IsSchema s] [LeanDb.Model.Entity Profile]
    (app : NativeApp s Profile) (config : AppConfig) (postgres : PostgresConfig := {})
    (k : Context s Profile → Service → IO α) : IO α := do
  let url ← postgresUrl config
  let cookies ← match Auth.CookieConfig.create
      (config.origin.getD s!"http://127.0.0.1:{config.port.toNat}") config.development with
    | .ok cookies => pure cookies
    | .error _ => throw (IO.userError "invalid app cookie origin")
  let codecs ← contractCodecs
  let dummyHash ← hashPassword (← Tokens.generate)
  PostgresServer.verify s url postgres app.migrations
  let observe := !(postgres.publicEntities.isEmpty && postgres.authenticatedEntities.isEmpty)
  let server ← PostgresServer.open url postgres observe
  let fresh := clock config.clockFile
  try
    let context : Context s Profile := {
      profile := app.profile
      store := app.store
      cookies
      fresh
      dummyHash
      kdf := { active := ← Std.Mutex.new 0, runs := some (← Std.Mutex.new 0) } }
    match app.build context codecs with
    | .error errors => throw (IO.userError
        s!"app publication assembly failed: {errors.toList.map fun error => (error.code, error.params)}")
    | .ok publication =>
      let invalidations := server.feed.map fun feed =>
        postgresInvalidations feed postgres.publicEntities
          (postgresSessionEntities context server.pool fresh postgres.authenticatedEntities)
      let routes ← postgresRoutes publication server fresh invalidations
      k context (routerService (withPages routes (app.pages context)) publication.bodyFormat codecs)
  finally
    logPoolDrained (← server.close)

/-- Serve an app with accounts on PostgreSQL until SIGTERM/SIGINT, then drain: the transport,
the request pool, the SSE producers, the invalidation feed and the connection pool. -/
def NativeApp.servePostgres {s Profile} [IsSchema s] [LeanDb.Model.Entity Profile]
    (app : NativeApp s Profile) (config : AppConfig) (postgres : PostgresConfig := {}) : IO Unit :=
  app.withPostgres config postgres fun _ service => do
    LeanApi.serve service { host := config.host, port := config.port, drainTimeoutMs := postgres.drainTimeoutMs }
    logDrained (← LeanApi.Http.sseStreams.drain postgres.drainTimeoutMs (stopAdmitting := false))

/-- The app executable on either backend: with a PostgreSQL URL (`LEANAPP_POSTGRES_URL`,
`--postgres-url`) it serves on PostgreSQL (`migrate --check` / `migrate` run LeanDB's
PostgreSQL gate); otherwise it is `NativeApp.main` (SQLite). -/
def NativeApp.mainPostgres {s Profile} [IsSchema s] [LeanDb.Model.Entity Profile]
    (app : NativeApp s Profile) (args : List String) (config : AppConfig := {})
    (postgres : PostgresConfig := {}) : IO UInt32 := do
  if let some code ← partitionedMigrate? s config postgres app.migrations args then return code
  runApp s app.migrations app.emitClient
    (fun config => if config.postgresUrl.isSome then app.servePostgres config postgres
      else app.withService config fun _ service => serveSqlite service config postgres.drainTimeoutMs)
    args config

/-- The app executable: on PostgreSQL when `LEANAPP_POSTGRES_URL` (or `--postgres-url`) is set
(with the default `PostgresConfig`; `mainPostgres` takes the app's own), otherwise on SQLite.
`migrate --check` / `migrate` run the chosen backend's gate. -/
def NativeApp.main {s Profile} [IsSchema s] [LeanDb.Model.Entity Profile]
    (app : NativeApp s Profile) (args : List String) (config : AppConfig := {}) : IO UInt32 :=
  app.mainPostgres args config

/-- A `main : IO Unit` (no arguments) still gets the startup gate and exits with the
gate's code on refusal. The `migrate` commands need `main (args)` with `NativeApp.main`. -/
def NativeApp.serve {s Profile} [IsSchema s] [LeanDb.Model.Entity Profile]
    (app : NativeApp s Profile) (config : AppConfig := {}) : IO Unit := do
  let code ← app.main [] config
  unless code == 0 do IO.Process.exit code.toUInt8

/-! ## Apps with no accounts -/

/-- `NativeApp.withPostgres` for an app with no accounts. Its `postgresPublicEntities` join
`postgres.publicEntities`. -/
def PublicApp.withPostgres {s} [IsSchema s] (app : PublicApp s) (config : AppConfig)
    (postgres : PostgresConfig := {}) (k : Service → IO α) : IO α := do
  let url ← postgresUrl config
  let codecs ← contractCodecs
  let postgres := { postgres with
    publicEntities := (postgres.publicEntities ++ app.postgresPublicEntities).eraseDups }
  PostgresServer.verify s url postgres app.migrations
  match app.build codecs with
  | .error errors => throw (IO.userError
      s!"app publication assembly failed: {errors.toList.map fun error => (error.code, error.params)}")
  | .ok publication =>
    let server ← PostgresServer.open url postgres (!postgres.publicEntities.isEmpty)
    try
      let invalidations := server.feed.map fun feed => postgresInvalidations feed postgres.publicEntities
      let routes ← postgresRoutes publication server (clock config.clockFile) invalidations
      k (routerService (withPages routes app.pages) publication.bodyFormat codecs)
    finally
      logPoolDrained (← server.close)

def PublicApp.servePostgres {s} [IsSchema s] (app : PublicApp s) (config : AppConfig)
    (postgres : PostgresConfig := {}) : IO Unit :=
  app.withPostgres config postgres fun service => do
    LeanApi.serve service { host := config.host, port := config.port, drainTimeoutMs := postgres.drainTimeoutMs }
    logDrained (← LeanApi.Http.sseStreams.drain postgres.drainTimeoutMs (stopAdmitting := false))

def PublicApp.mainPostgres {s} [IsSchema s] (app : PublicApp s) (args : List String)
    (config : AppConfig := {}) (postgres : PostgresConfig := {}) : IO UInt32 := do
  if let some code ← partitionedMigrate? s config postgres app.migrations args then return code
  runApp s app.migrations app.emitClient
    (fun config => if config.postgresUrl.isSome then app.servePostgres config postgres
      else app.withService config fun service => serveSqlite service config postgres.drainTimeoutMs)
    args config

/-- The executable on either backend (see `NativeApp.main`). -/
def PublicApp.main {s} [IsSchema s] (app : PublicApp s) (args : List String) (config : AppConfig := {}) : IO UInt32 :=
  app.mainPostgres args config

def PublicApp.serve {s} [IsSchema s] (app : PublicApp s) (config : AppConfig := {}) : IO Unit := do
  let code ← app.main [] config
  unless code == 0 do IO.Process.exit code.toUInt8

/-- The `Std.Http` handler of an app with no accounts served on PostgreSQL, for a host that owns
its own listener: `k` receives it while the backend is open. -/
def PublicApp.postgresAppHandler {s} [IsSchema s] (app : PublicApp s) (config : AppConfig)
    (postgres : PostgresConfig := {}) (k : (Std.Http.Request Std.Http.Body.Stream →
      Std.Async.ContextAsync (Std.Http.Response Std.Http.Body.Any)) → IO α) : IO α :=
  app.withPostgres config postgres fun service => k service.handler

/-- The `Std.Http` handler of an app with accounts served on PostgreSQL, for a host that owns
its own listener: `k` receives it (and the context) while the backend is open. -/
def NativeApp.postgresAppHandler {s Profile} [IsSchema s] [LeanDb.Model.Entity Profile]
    (app : NativeApp s Profile) (config : AppConfig) (postgres : PostgresConfig := {})
    (k : Context s Profile → (Std.Http.Request Std.Http.Body.Stream →
      Std.Async.ContextAsync (Std.Http.Response Std.Http.Body.Any)) → IO α) : IO α :=
  app.withPostgres config postgres fun context service => k context service.handler

/-! ## Apps with a gateway -/

/-- The invalidation allowlist of a gateway request: `entities` when the gateway verified a
signed-in user (`GatewayConfig.verify`), otherwise 401. -/
def gatewayEntities (gateway : GatewayConfig) (entities : List String) (req : Req) :
    IO (Except LeanApi.Problem (List String)) :=
  pure (match gateway.verify req with
    | .ok (some _) => .ok entities
    | _ => .error (LeanApi.Problem.make 401))

/-- `NativeApp.withPostgres` for an app whose users sign in at a gateway: the gateway's identity
comes from each request (`gateway`), so there is no session storage; signed-in clients observe
`postgres.authenticatedEntities` on `/_lean/events`. -/
def GatewayApp.withPostgres {s A} [IsSchema s] (app : GatewayApp s A) (config : AppConfig)
    (gateway : GatewayConfig) (postgres : PostgresConfig := {}) (k : Service → IO α) : IO α := do
  let url ← postgresUrl config
  let codecs ← contractCodecs
  PostgresServer.verify s url postgres app.migrations
  match app.build gateway codecs with
  | .error errors => throw (IO.userError
      s!"app publication assembly failed: {errors.toList.map fun error => (error.code, error.params)}")
  | .ok publication =>
    let observe := !(postgres.publicEntities.isEmpty && postgres.authenticatedEntities.isEmpty)
    let server ← PostgresServer.open url postgres observe
    try
      let invalidations := server.feed.map fun feed =>
        postgresInvalidations feed postgres.publicEntities (gatewayEntities gateway postgres.authenticatedEntities)
      let routes ← postgresRoutes publication server (clock config.clockFile) invalidations
      k (routerService (withPages routes app.pages) publication.bodyFormat codecs)
    finally
      logPoolDrained (← server.close)

/-- Serve a gateway app on PostgreSQL until SIGTERM/SIGINT, then drain gracefully. -/
def GatewayApp.servePostgres {s A} [IsSchema s] (app : GatewayApp s A) (config : AppConfig)
    (gateway : GatewayConfig) (postgres : PostgresConfig := {}) : IO Unit :=
  app.withPostgres config gateway postgres fun service => do
    LeanApi.serve service { host := config.host, port := config.port, drainTimeoutMs := postgres.drainTimeoutMs }
    logDrained (← LeanApi.Http.sseStreams.drain postgres.drainTimeoutMs (stopAdmitting := false))

/-- A gateway app's executable on either backend (see `NativeApp.mainPostgres`). The gateway
configuration's secret may come from `LEANAPP_GATEWAY_SECRET`. -/
def GatewayApp.mainPostgres {s A} [IsSchema s] (app : GatewayApp s A) (args : List String)
    (config : AppConfig := {}) (gateway : GatewayConfig := {}) (postgres : PostgresConfig := {}) : IO UInt32 := do
  let gateway ← gateway.configure
  if let some code ← partitionedMigrate? s config postgres app.migrations args then return code
  runApp s app.migrations app.emitClient
    (fun config => if config.postgresUrl.isSome then app.servePostgres config gateway postgres
      else app.withService config gateway fun service => serveSqlite service config postgres.drainTimeoutMs)
    args config

/-- The executable on either backend (see `NativeApp.main`). -/
def GatewayApp.main {s A} [IsSchema s] (app : GatewayApp s A) (args : List String)
    (config : AppConfig := {}) (gateway : GatewayConfig := {}) : IO UInt32 :=
  app.mainPostgres args config gateway

def GatewayApp.serve {s A} [IsSchema s] (app : GatewayApp s A) (config : AppConfig := {})
    (gateway : GatewayConfig := {}) : IO Unit := do
  let code ← app.main [] config gateway
  unless code == 0 do IO.Process.exit code.toUInt8

/-- The `Std.Http` handler of a gateway app served on PostgreSQL, for a host that owns its own
listener: `k` receives it while the backend is open. -/
def GatewayApp.postgresAppHandler {s A} [IsSchema s] (app : GatewayApp s A) (config : AppConfig)
    (gateway : GatewayConfig) (postgres : PostgresConfig := {})
    (k : (Std.Http.Request Std.Http.Body.Stream →
      Std.Async.ContextAsync (Std.Http.Response Std.Http.Body.Any)) → IO α) : IO α :=
  app.withPostgres config gateway postgres fun service => k service.handler

end LeanApi.Native
