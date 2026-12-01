import TestsNative.PostApp
import TestsNative.HttpWire
import LeanApi.Native

/-! # PostgreSQL runtime parity (THE-287, LAPI-4)

`leanapi_native_checks postgres` runs the offline checks always, and the live checks when
`LEANDB_PG_URL` (or `LEANAPI_TEST_PG_URL`) names a PostgreSQL database it may write to. The
live checks create and drop their own schemas (`lapi4_*`), never anything else.

* **Accounts** (`PostApp`, the post's app with `authentication := Person with Credential`),
  served by `NativeApp.withPostgres`: sign-up and sign-in with KDF work prepared before the
  transaction (one KDF run each, the dummy hash for an unknown account, identical bytes for an
  unknown email and a wrong password), session rotation, bearer and cookie sessions (CSRF and
  Origin on cookie mutations), `SignedIn` and `Option SignedIn` actors, typed domain errors,
  conflicts as values, the native join, a cascade, and atomic sign-up (a late failure rolls
  the person and credential back and sets no cookie).
* **Partitions and views** (`PgParity`, a public app): `partition%` over two PostgreSQL schemas
  (`lapi4_benchmarks`, read-only, and `lapi4_app`), a multi-join `view%` v2 with renames,
  `derived`, `where` and a pruned twin, `.byKey`, `.byId` and `principal` views; the same
  requests on SQLite and on PostgreSQL answer the same bytes. Rollback on a domain error,
  ETags and `/_lean/events` invalidations, the read-only partition verified through a read-only
  role, and a row written by a newer binary (`deriving Versioned`) answering
  `503 storage.version_ahead`.
* **Serving**: `drainPostgresPool` waits for checked-out connections (and reports a deadline),
  and the app's executable (`mainPostgres`, run as `leanapi_native_checks postgres serve`)
  passes its startup gate, answers over TCP, and drains gracefully on SIGTERM. -/

namespace PgParity
open LeanDb.Model LeanApi.Core

inductive Family where
  | gemm | attention
  deriving Domain, BEq

partition% Evidence as "lapi4_benchmarks" (published := .readOnly)
partition% Workspace as "lapi4_app"

namespace Evidence

structure Kernel where
  slug : String
  title : String
  family : Family
  published : Bool
  deriving Entity
constraint Kernel.bySlug : unique slug

structure Campaign where
  label : String
  gpu : String
  deriving Entity

end Evidence

namespace Workspace

structure Run where
  kernel : Ref Evidence.Kernel
  campaign : Ref Evidence.Campaign
  owner : String
  note : String
  visible : Bool
  actualNs : Nat
  simulatedNs : Nat
  deriving Entity
index Run.byVisibleNote : (visible, note)
index Run.byOwnerNote : (owner, note)

structure NoteV1 where
  text : String
  deriving Domain

structure NoteV2 where
  text : String
  pinned : Bool
  deriving Domain

/-- A persisted, evolving record (LDB-2): `v1` was plain text, this binary appends `v2`. -/
inductive StoredNote where
  | v1 (note : NoteV1)
  | v2 (note : NoteV2)
  deriving Versioned

def StoredNote.latest : StoredNote → NoteV2
  | .v1 note => { text := note.text, pinned := false }
  | .v2 note => note

structure Journal where
  title : String
  body : StoredNote
  deriving Entity

end Workspace

open Evidence Workspace

/-! ## Views (`view%` v2) -/

/-- Two joins into the read-only partition, renames, derived columns (one over projected
joined names, one over base columns read but never sent), a static `where`, a keyset page. -/
view% RunBoard from Run where
  join := [k : Kernel on kernel, c : Campaign on campaign]
  fields := [id, note, title := k.title, slug := k.slug, gpu := c.gpu]
  derived := [headline := title ++ " @ " ++ gpu, gap := actualNs - simulatedNs]
  where := [visible == true]
  orderBy := [note]
  defaultOrder := .asc .note
  page := .cursor (defaultLimit := 2, maxLimit := 10, count := true)
  requireIndex := true

/-- The same read set with column-liveness pruning: identical rows, order and cursors. -/
view% RunBoardPruned from Run where
  join := [k : Kernel on kernel, c : Campaign on campaign]
  fields := [id, note, title := k.title, slug := k.slug, gpu := c.gpu]
  derived := [headline := title ++ " @ " ++ gpu, gap := actualNs - simulatedNs]
  where := [visible == true]
  orderBy := [note]
  defaultOrder := .asc .note
  page := .cursor (defaultLimit := 2, maxLimit := 10, count := true)
  requireIndex := true
  prune := true

/-- `.byKey`: a declared unique constraint's fields are the input; a hidden row is `none`. -/
view% KernelCard from Kernel where
  fields := [slug, title, family]
  where := [published == true]
  page := .byKey bySlug

/-- `.byId` across a join. -/
view% RunCard from Run where
  join := [k : Kernel on kernel]
  fields := [id, note, title := k.title]
  page := .byId

/-- Principal-scoped: the owner value is the query's first argument, never projected. -/
view% MyRuns from Run where
  join := [k : Kernel on kernel]
  fields := [id, note, title := k.title]
  principal := owner
  orderBy := [note]
  defaultOrder := .asc .note
  page := .cursor (defaultLimit := 10, maxLimit := 10, count := true)
  requireIndex := true

/-! ## Operations -/

def board (cursor : Option PageCursor) : ReadOp Empty (PageResult RunBoard) :=
  RunBoard.query { cursor }

def boardPruned (cursor : Option PageCursor) : ReadOp Empty (PageResult RunBoardPruned) :=
  RunBoardPruned.query { cursor }

def kernel (slug : String) : ReadOp Empty (Option KernelCard) :=
  KernelCard.query { slug }

def run (id : Ref Run) : ReadOp Empty (Option RunCard) :=
  RunCard.query { id }

def mine (owner : String) : ReadOp Empty (PageResult MyRuns) :=
  MyRuns.query owner {}

inductive ReadError where
  | notFound

def journal (id : Ref Journal) : ReadOp ReadError String := do
  let some row ← Journal.find id | throw .notFound
  return row.body.latest.text

inductive AddError where
  | unknownKernel
  | rejected

/-- Writes the writable partition only; a late domain error rolls the insert back. -/
def addRun (slug : String) (campaign : Ref Campaign) (owner : String) (note : String)
    (visible : Bool) (actualNs : Nat) (simulatedNs : Nat) (reject : Bool) : Op AddError (Ref Run) := do
  let some k ← Kernel.findBy slug | throw .unknownKernel
  let id ← Run.insert { kernel := k.id, campaign, owner, note, visible, actualNs, simulatedNs }
  if reject then throw .rejected
  return id

def addJournal (title : String) (text : String) : Op Empty (Ref Journal) :=
  Journal.insert { title, body := StoredNote.store { text, pinned := true } }

def api : Api := [
  getQuery "/board" board,
  getQuery "/board-pruned" boardPruned,
  get "/kernels/:slug" kernel,
  get "/runs/:id" run,
  getQuery "/mine" mine,
  get "/journals/:id" journal,
  post "/runs" addRun,
  post "/journals" addJournal
]

/-- Public, request-independent reads: conditional GETs over the entities they read. -/
instance : QueryCache board.operation where
  policy := .publicETag
  readEntities := [Invalidation.entityName Run, Invalidation.entityName Kernel,
    Invalidation.entityName Campaign]

/-- The read-only partition's seeder: an unpublished program. -/
def seed : DB Nat := do
  let .ok _ ← Kernel.insert { slug := "gemm-fp8", title := "FP8 GEMM", family := .gemm, published := true }
    | return 0
  let .ok _ ← Kernel.insert { slug := "flash-attn", title := "Flash attention", family := .attention, published := true }
    | return 0
  let .ok _ ← Kernel.insert { slug := "draft", title := "Unpublished", family := .gemm, published := false }
    | return 0
  let _ ← Campaign.insert { label := "launch", gpu := "H200" }
  let _ ← Campaign.insert { label := "refresh", gpu := "B200" }
  return 5

derive_requirements seed

native_schema% Database := Evidence.Kernel, Evidence.Campaign, Workspace.Run, Workspace.Journal

open LeanApi.Native in
/-- The app, assembled exactly as `app%` assembles a public api (its entities live in partition
namespaces, which are not types). -/
def app : PublicApp Database where
  build := fun codecs => Application.create [
    Published.withOperationMetadata board.operation <| assemblePublicQueryAt codecs
      (route_binding% getQuery "/board" board.operation) board.operation
      (board.Requirements.infer (resources := resources Database)),
    Published.withOperationMetadata boardPruned.operation <| assemblePublicQueryAt codecs
      (route_binding% getQuery "/board-pruned" boardPruned.operation) boardPruned.operation
      (boardPruned.Requirements.infer (resources := resources Database)),
    Published.withOperationMetadata kernel.operation <| assemblePublicQueryAt codecs
      (route_binding% get "/kernels/:slug" kernel.operation) kernel.operation
      (kernel.Requirements.infer (resources := resources Database)),
    Published.withOperationMetadata run.operation <| assemblePublicQueryAt codecs
      (route_binding% get "/runs/:id" run.operation) run.operation
      (run.Requirements.infer (resources := resources Database)),
    Published.withOperationMetadata mine.operation <| assemblePublicQueryAt codecs
      (route_binding% getQuery "/mine" mine.operation) mine.operation
      (mine.Requirements.infer (resources := resources Database)),
    Published.withOperationMetadata journal.operation <| assemblePublicQueryAt codecs
      (route_binding% get "/journals/:id" journal.operation) journal.operation
      (journal.Requirements.infer (resources := resources Database)),
    Published.withOperationMetadata addRun.operation <| assemblePublicCommandAt codecs
      (route_binding% post "/runs" addRun.operation) addRun.operation
      (addRun.Requirements.infer (resources := resources Database)),
    Published.withOperationMetadata addJournal.operation <| assemblePublicCommandAt codecs
      (route_binding% post "/journals" addJournal.operation) addJournal.operation
      (addJournal.Requirements.infer (resources := resources Database))]
  descriptions := []

end PgParity

/-! ## Checks -/

namespace PgParityChecks
open Lean LeanApi LeanApi.Native LeanDb Ontology

structure Results where
  passed : Nat := 0
  failed : List String := []

abbrev CheckM := StateT Results IO

def expect (condition : Bool) (label : String) : CheckM Unit :=
  modify fun r => if condition then { r with passed := r.passed + 1 } else { r with failed := r.failed ++ [label] }

private def must (what : String) (result : Except ε α) : IO α :=
  match result with
  | .ok value => pure value
  | .error _ => throw (IO.userError what)

private def codecs : IO Contract.Http.Codecs := must "contract codecs" Contract.Http.codecs

def jsonOf (reply : LeanApi.Test.Reply) : Json := (Json.parse reply.body).toOption.getD .null
def okOf (reply : LeanApi.Test.Reply) : Json := (jsonOf reply).getObjValD "ok"

/-! ### PostgreSQL administration (the test's own schemas only) -/

private def pgExpect (what : String) (result : Except Postgres.PgError α) : IO α :=
  match result with
  | .ok value => pure value
  | .error err => throw (IO.userError s!"{what}: {err.message}")

/-- Run statements on a fresh administrative connection. -/
def admin (url : String) (statements : List String) : IO Unit := do
  let conn ← pgExpect "admin connection" (← Postgres.Conn.connectUrl url)
  try
    for sql in statements do pgExpect sql (← conn.execUnit sql)
  finally conn.close

/-- Statements that may fail (privileges on a shared server): `false` when one does. -/
def adminTry (url : String) (statements : List String) : IO Bool := do
  try admin url statements; return true catch _ => return false

/-- The first column of the first row, as text (`none`: no row). -/
def scalar (url : String) (sql : String) : IO (Option String) := do
  let conn ← pgExpect "admin connection" (← Postgres.Conn.connectUrl url)
  try
    let row ← pgExpect sql (← Postgres.PgM.run conn (Postgres.queryOne? sql #[]))
    match row with
    | none => return none
    | some row => return some (← pgExpect "scalar" (row.getAs (α := String) 0))
  finally conn.close

def count (url : String) (table : String) (condition : String := "") : IO Nat := do
  let suffix := if condition.isEmpty then "" else s!" WHERE {condition}"
  let text ← scalar url s!"SELECT count(*)::text FROM {table}{suffix}"
  return (text.bind String.toNat?).getD 1000000

def placement (url : String) (table : String) : IO (Option String) :=
  scalar url ("SELECT n.nspname::text FROM pg_catalog.pg_class c JOIN pg_catalog.pg_namespace n " ++
    s!"ON n.oid = c.relnamespace WHERE c.relname = '{table}' AND c.relkind = 'r'")

/-- A URL for another role on the same server and database. -/
def withCredentials (url : String) (user password : String) : Option String := do
  let rest ← (url.splitOn "://")[1]?
  let scheme := (url.splitOn "://").headD "postgres"
  let hostPart ← (rest.splitOn "@")[1]?
  return s!"{scheme}://{user}:{password}@{hostPart}"

/-! ### Server-sent events over the HTTP wire -/

open Std Std.Http Std.Http.Internal Std.Async in
/-- Subscribe on `/_lean/events`, run `commit`, and wait for `marker` on the stream. -/
def observe (service : Service) (target : String) (headers : List (String × String))
    (marker : String) (commit : IO Unit) : IO Unit := do
  let (client, server) ← Mock.new
  let handler := Std.Http.Server.Handler.ofFn (service.handler (fun _ => pure ()))
  Async.block <| ContextAsync.run do
    let connection ← ContextAsync.async <| Std.Http.Server.serveConnection server handler
      { lingeringTimeout := 1000, generateDate := false }
    try
      let extra := String.join (headers.map fun (name, value) => s!"{name}: {value}\r\n")
      client.send s!"GET {target} HTTP/1.1\r\nHost: test\r\nAccept: text/event-stream\r\n{extra}\r\n".toUTF8
      let hello ← HttpWireChecks.waitFor client ": connected\n\n"
      commit
      discard <| HttpWireChecks.waitFor client marker hello
      client.close
      await connection
    finally
      client.close
      ContextAsync.cancel .cancel

def invalidated (entity : String) : String :=
  "event: invalidate\ndata: {\"entity\":\"" ++ entity ++ "\""

/-! ### The partitioned app -/

def runEntity : String := Model.Invalidation.entityName PgParity.Workspace.Run

def partitionConfig : PostgresConfig :=
  { tables := PgParity.Database.partitionSchemas, readOnly := ["lapi4_benchmarks"],
    publicEntities := [runEntity], drainTimeoutMs := 5000 }

def runBody (slug : String) (campaign : Nat) (owner note : String) (visible : Bool)
    (actual simulated : Nat) (reject : Bool := false) : Json :=
  .mkObj [("slug", .str slug), ("campaign", toJson campaign), ("owner", .str owner), ("note", .str note),
    ("visible", toJson visible), ("actualNs", toJson actual), ("simulatedNs", toJson simulated),
    ("reject", toJson reject)]

/-- The reads compared byte for byte between SQLite and PostgreSQL. -/
def reads : List String :=
  ["/board", "/board-pruned", "/kernels/gemm-fp8", "/kernels/draft", "/kernels/missing", "/runs/1",
   "/runs/99", "/mine?owner=ada", "/mine?owner=bob", "/mine?owner=zed", "/journals/1", "/journals/7"]

/-- The writes and checks both backends share; the replies of `reads`, in order. -/
def exercise (backend : String) (svc : Service) : CheckM (List String) := do
  let post := fun (body : Json) => (LeanApi.Test.postJson svc "/runs" body : IO LeanApi.Test.Reply)
  let r1 ← post (runBody "gemm-fp8" 1 "ada" "alpha" true 900 850)
  let r2 ← post (runBody "flash-attn" 2 "ada" "beta" true 1200 1100)
  let r3 ← post (runBody "gemm-fp8" 2 "bob" "gamma" true 700 650)
  let r4 ← post (runBody "flash-attn" 1 "bob" "delta" false 400 390)
  expect ([r1, r2, r3, r4].map (·.body) == ["{\"ok\":1}", "{\"ok\":2}", "{\"ok\":3}", "{\"ok\":4}"])
    s!"{backend}: four runs written into the writable partition"
  let unknown ← post (runBody "nope" 1 "ada" "x" true 1 1)
  expect (unknown.status == 422 && unknown.body == "{\"error\":\"unknownKernel\"}") s!"{backend}: unknownKernel"
  let rejected ← post (runBody "gemm-fp8" 1 "ada" "rolled back" true 1 1 (reject := true))
  expect (rejected.status == 422 && rejected.body == "{\"error\":\"rejected\"}") s!"{backend}: late domain error"
  let journal ← LeanApi.Test.postJson svc "/journals" (.mkObj [("title", .str "log"), ("text", .str "first entry")])
  expect (journal.body == "{\"ok\":1}") s!"{backend}: a versioned value written as v2"
  -- The multi-join view: two pages through the keyset cursor, derived columns, `where`.
  let first ← LeanApi.Test.get svc "/board"
  let page := okOf first
  let rows := match page.getObjValD "rows" with | .arr rows => rows.toList | _ => []
  expect (first.status == 200 && rows.map (·.getObjValD "note") == [.str "alpha", .str "beta"] &&
    page.getObjValD "totalCount" == .mkObj [("tag", .str "some"), ("value", toJson (3 : Nat))])
    s!"{backend}: board page 1 and count (hidden row excluded): {first.body}"
  expect (rows.head?.map (·.getObjValD "headline") == some (.str "FP8 GEMM @ H200") &&
    rows.head?.map (·.getObjValD "gap") == some (toJson (50 : Nat)) &&
    rows.head?.map (·.getObjValD "slug") == some (.str "gemm-fp8") &&
    (rows.head?.map (·.getObjValD "actualNs")) == some .null) s!"{backend}: renames and derived columns, derived inputs not sent"
  let cursor := match (page.getObjValD "nextCursor").getObjValD "value" with | .str token => token | _ => ""
  let second ← LeanApi.Test.get svc s!"/board?cursor={cursor}"
  let rows2 := match (okOf second).getObjValD "rows" with | .arr rows => rows.toList | _ => []
  expect (rows2.map (·.getObjValD "note") == [.str "gamma"] &&
      ((okOf second).getObjValD "nextCursor").getObjValD "tag" == .str "none")
    s!"{backend}: board page 2 through the cursor: {second.body}"
  let pruned ← LeanApi.Test.get svc "/board-pruned"
  expect (okOf pruned == okOf first) s!"{backend}: pruning keeps rows, order and cursor"
  let replies ← reads.mapM fun target => (LeanApi.Test.get svc target : IO LeanApi.Test.Reply)
  return replies.map fun reply => s!"{reply.status} {reply.body}"

def offlinePartitions : CheckM Unit := do
  let config := partitionConfig
  expect (config.partitions == ["lapi4_benchmarks", "lapi4_app"] && config.writablePartitions == ["lapi4_app"] &&
    config.readOnlyPartitions == ["lapi4_benchmarks"]) "partition% map: two PostgreSQL schemas, one read-only"
  expect (PgParity.Database.partitionSchemas.lookup "lapi4_app_run" == some "lapi4_app" &&
    PgParity.Database.partitionSchemas.lookup "lapi4_benchmarks_kernel" == some "lapi4_benchmarks")
    "native_schema% places each table in its partition's schema"
  expect (config.primarySchema == some "lapi4_app" && config.searchTail matches .ok (some "\"lapi4_benchmarks\""))
    "serving schema: the writable partition, the read-only one on its search_path"
  match config.servingPool "postgres://u:p@127.0.0.1:1/db?sslmode=disable" with
  | .ok pool =>
    expect (pool.conn.schema == some "lapi4_app" && pool.conn.searchPath == some "\"lapi4_benchmarks\"")
      "serving pool bound to the server schema"
  | .error _ => expect false "serving pool configuration"
  let explicit := { config with schema := some "srv" }
  expect (explicit.primarySchema == some "srv" &&
    explicit.searchTail matches .ok (some "\"lapi4_app\", \"lapi4_benchmarks\""))
    "an explicit server schema lists every partition, writable first"
  let plain : PostgresConfig := {}
  expect (plain.primarySchema == none && plain.searchTail matches .ok none) "unpartitioned: the URL's own schema"

def offlineFaults : CheckM Unit := do
  let codecs ← codecs
  let ahead : DbFault := .corruption "lapi4_app_journal.body: versioned.unknown_version"
  match postgresFaultReply .plain codecs ahead with
  | .ok reply =>
    expect (reply.status == 503 && reply.header? "x-leanapp-error" == some "storage.version_ahead" &&
      reply.header? "retry-after" == some "1" && reply.bodyText == "{\"error\":\"unavailable\"}")
      "version ahead (plain): 503 storage.version_ahead, retryable"
  | .error _ => expect false "version ahead (plain) must be a reply"
  match postgresFaultReply .envelope codecs ahead with
  | .ok reply =>
    expect (reply.status == 503 && (reply.bodyText.splitOn "storage.version_ahead").length == 2 &&
      reply.header? "retry-after" == some "1") "version ahead (envelope): 503 storage.version_ahead"
  | .error _ => expect false "version ahead (envelope) must be a reply"
  let corrupt : DbFault := .corruption "lapi4_app_journal.body: decode.missing_field"
  expect (postgresFaultReply .plain codecs corrupt matches .error (.corruption _)) "a corrupt row stays a fault"
  expect ((databaseReplyAt .plain corrupt).status == 500 &&
    (databaseReplyAt .plain corrupt).header? "x-leanapp-error" == some "storage.corrupt") "corrupt: 500 storage.corrupt"
  expect (postgresFaultReply .plain codecs (.locking "40001") matches .error (.locking _)) "locking stays retryable fault"

def offlinePublications : CheckM Unit := do
  let codecs ← codecs
  let pool ← Postgres.Pool.new { conn := { port := 1 }, maxConnections := 1 }
  let .ok pool := pool | expect false "offline pool"; return
  match PgParity.app.build codecs with
  | .error _ => expect false "partition app assembles"
  | .ok publication =>
    expect (publication.publications.all (·.postgres.isSome)) "public app: every route has a PostgreSQL endpoint"
    expect (match publication.routesPostgres pool Env.fresh {} with
      | .ok routes => routes.length == publication.publications.length + 1 | .error _ => false)
      "public app: PostgreSQL routes (and the manifest)"
  -- An app with accounts (`PostApp`): authored, authenticated and anonymous routes alike.
  let directory : System.FilePath := ".lake/test-db" / s!"pg-parity-offline-{← Tokens.generate}"
  IO.FS.createDirAll directory
  let covered ← PostApp.withService { database := directory / "post.sqlite" } fun context _ => do
    match PostApp.build context codecs with
    | .error _ => pure false
    | .ok publication =>
      pure (publication.publications.all (·.postgres.isSome) &&
        (publication.routesPostgres pool Env.fresh {}) matches .ok _)
  expect covered "accounts app: every route (sign-up, sign-in, SignedIn, Option SignedIn) has a PostgreSQL endpoint"
  pool.close
  IO.FS.removeDirAll directory

def offline : CheckM Unit := do
  offlineFaults
  offlinePartitions
  offlinePublications

/-! ### Live: partitions, views, ETags, invalidations, version-ahead -/

private def seedPostgres (url : String) : IO Unit := do
  let conn ← pgExpect "seed connection" (← Postgres.Conn.connectUrl url)
  try
    pgExpect "seed search_path" (← conn.execUnit "SET search_path TO \"lapi4_benchmarks\"")
    let seeded ← pgExpect "seed" (← Postgres.PgM.run conn (Postgres.runCommand (s := PgParity.Database)
      (PgParity.seed.withResources PgParity.seed.Requirements.infer)))
    unless seeded matches .ok 5 do throw (IO.userError "seed the read-only partition")
  finally conn.close

private def seedSqlite (path : System.FilePath) : IO Unit := do
  let dc ← DbConns.open path (IsSchema.specs PgParity.Database) 1
  try
    let seeded ← DbM.run dc.writer.conn (LeanDb.Native.runCommand (s := PgParity.Database)
      (PgParity.seed.withResources PgParity.seed.Requirements.infer))
    unless seeded matches .ok (.ok (.ok 5)) do throw (IO.userError "seed SQLite")
  finally dc.close

def dropPartitions (url : String) : IO Unit :=
  admin url ["DROP SCHEMA IF EXISTS \"lapi4_app\" CASCADE", "DROP SCHEMA IF EXISTS \"lapi4_benchmarks\" CASCADE"]

def merge (results : Results) : CheckM Unit :=
  modify fun s => { s with passed := s.passed + results.passed, failed := s.failed ++ results.failed }

/-- PostgreSQL-only checks of the running partitioned app: rollback, ETags, invalidations and
version-ahead rows. -/
def postgresOnly (url : String) (svc : Service) : CheckM Unit := do
  expect ((← count url "\"lapi4_app\".\"lapi4_app_run\"") == 4) "postgres: the late domain error left no row"
  -- ETags over the entity revisions; a rolled-back command does not advance them.
  let tagged ← LeanApi.Test.get svc "/board"
  let tag := (tagged.header? "etag").getD ""
  expect (!tag.isEmpty && tagged.header? "cache-control" == some "public, max-age=0")
    s!"postgres: public view answered with an ETag ({tagged.header? "cache-control"})"
  expect ((← LeanApi.Test.get svc "/board" [("if-none-match", tag)]).status == 304)
    "postgres: conditional GET is 304"
  discard <| LeanApi.Test.postJson svc "/runs" (runBody "gemm-fp8" 1 "ada" "again rolled back" true 1 1 (reject := true))
  expect ((← LeanApi.Test.get svc "/board" [("if-none-match", tag)]).status == 304)
    "postgres: a rolled-back command does not advance the revision"
  -- `/_lean/events`: a committed write is announced on the stream.
  let committed ← IO.mkRef false
  observe svc s!"/_lean/events?entities={runEntity}" [] (invalidated runEntity) do
    let reply ← LeanApi.Test.postJson svc "/runs" (runBody "flash-attn" 2 "cleo" "epsilon" true 300 280)
    committed.set (reply.status == 200)
  expect (← committed.get) "postgres: the observed command committed and was announced"
  let changed ← LeanApi.Test.get svc "/board" [("if-none-match", tag)]
  expect (changed.status == 200 && changed.header? "etag" != some tag) "postgres: the commit invalidated the ETag"
  expect ((← LeanApi.Test.get svc "/_lean/events?entities=unknown" [("accept", "text/event-stream")]).status == 401)
    "postgres: the feed refuses an entity outside its allowlist"
  -- A row written by a newer binary: 503 storage.version_ahead, never 500 storage.corrupt.
  admin url ["UPDATE \"lapi4_app\".\"lapi4_app_journal\" SET body = " ++
    "'{\"tag\":\"v9\",\"value\":{\"note\":{\"text\":\"from the future\"}}}' WHERE id = 1"]
  let ahead ← LeanApi.Test.get svc "/journals/1"
  expect (ahead.status == 503 && ahead.header? "x-leanapp-error" == some "storage.version_ahead" &&
    ahead.header? "retry-after" == some "1" && ahead.body == "{\"error\":\"unavailable\"}")
    s!"postgres: version ahead is 503 storage.version_ahead (got {ahead.status} {ahead.header? "x-leanapp-error"})"
  admin url ["UPDATE \"lapi4_app\".\"lapi4_app_journal\" SET body = " ++
    "'{\"tag\":\"v2\",\"value\":{\"note\":{\"text\":\"no pinned field\"}}}' WHERE id = 1"]
  let corrupt ← LeanApi.Test.get svc "/journals/1"
  expect (corrupt.status == 500 && corrupt.header? "x-leanapp-error" == some "storage.corrupt")
    s!"postgres: a malformed current-version row stays 500 storage.corrupt (got {corrupt.status})"

def livePartitions (url : String) : CheckM Unit := do
  let directory : System.FilePath := ".lake/test-db" / s!"pg-parity-{← Tokens.generate}"
  IO.FS.createDirAll directory
  IO.FS.writeFile (directory / "clock") "100"
  -- SQLite: the same app, the read-only partition seeded by the same unpublished program.
  seedSqlite (directory / "parity.sqlite")
  let sqliteConfig : AppConfig := { database := directory / "parity.sqlite", clockFile := some (directory / "clock") }
  let (sqliteReplies, sqliteResults) ← PgParity.app.withService sqliteConfig fun svc =>
    (exercise "sqlite" svc).run {}
  merge sqliteResults
  -- PostgreSQL: verify both partitions in their own schemas, seed, then serve.
  dropPartitions url
  PostgresServer.verify PgParity.Database url partitionConfig
  expect ((← placement url "lapi4_benchmarks_kernel") == some "lapi4_benchmarks" &&
    (← placement url "lapi4_benchmarks_campaign") == some "lapi4_benchmarks" &&
    (← placement url "lapi4_app_run") == some "lapi4_app" && (← placement url "lapi4_app_journal") == some "lapi4_app")
    "postgres: each partition's tables in its own PostgreSQL schema"
  seedPostgres url
  let config : AppConfig := { postgresUrl := some url, clockFile := some (directory / "clock") }
  let (replies, postgresResults) ← PgParity.app.withPostgres config partitionConfig fun svc => do
    let (replies, results) ← (exercise "postgres" svc).run {}
    let ((), results) ← (postgresOnly url svc).run results
    return (replies, results)
  merge postgresResults
  -- The same reads, byte for byte (taken before the PostgreSQL-only writes).
  for (target, (sqlite, postgres)) in reads.zip (sqliteReplies.zip replies) do
    expect (sqlite == postgres) s!"parity {target}: sqlite `{sqlite}` vs postgres `{postgres}`"
  expect (sqliteReplies.length == reads.length && replies.length == reads.length) "parity: every read compared"
  -- The startup gate refuses a partition whose stamp is not this binary's.
  admin url ["UPDATE \"lapi4_app\".\"_leandb_meta\" SET value = 'tampered' WHERE key = 'schema_fingerprint'"]
  let refused ← try PostgresServer.verify PgParity.Database url partitionConfig; pure false catch _ => pure true
  expect refused "postgres: the startup gate refuses a partition stamped by another schema"
  IO.FS.removeDirAll directory

/-- The read-only partition through a read-only role: verified without any write; a missing
read-only partition is refused rather than created. Skipped (reported) when the server does
not let the test create a role. -/
def liveReadOnlyRole (url : String) : CheckM Unit := do
  discard <| adminTry url ["DROP OWNED BY lapi4_reader"]
  discard <| adminTry url ["DROP ROLE IF EXISTS lapi4_reader"]
  let ok ← adminTry url [
    "CREATE ROLE lapi4_reader LOGIN PASSWORD 'lapi4-reader'",
    "GRANT USAGE ON SCHEMA \"lapi4_benchmarks\" TO lapi4_reader",
    "GRANT SELECT ON ALL TABLES IN SCHEMA \"lapi4_benchmarks\" TO lapi4_reader"]
  let some readerUrl := withCredentials url "lapi4_reader" "lapi4-reader" | expect false "reader URL"; return
  unless ok do
    IO.println "SKIP: read-only role (the server refused CREATE ROLE)"
    return
  -- Restore the stamp the previous check tampered with, through the server's own role.
  dropPartitions url
  PostgresServer.verify PgParity.Database url partitionConfig
  seedPostgres url
  discard <| adminTry url ["GRANT USAGE ON SCHEMA \"lapi4_benchmarks\" TO lapi4_reader",
    "GRANT SELECT ON ALL TABLES IN SCHEMA \"lapi4_benchmarks\" TO lapi4_reader"]
  let readOnly := { partitionConfig with readOnlyUrl := some readerUrl }
  let verified ← try PostgresServer.verify PgParity.Database url readOnly; pure true
    catch error => IO.eprintln s!"read-only verify: {error}"; pure false
  expect verified "postgres: the read-only partition verifies through a read-only role"
  admin url ["DROP SCHEMA \"lapi4_benchmarks\" CASCADE"]
  let refused ← try PostgresServer.verify PgParity.Database url readOnly; pure false catch _ => pure true
  expect (refused && (← scalar url "SELECT nspname::text FROM pg_catalog.pg_namespace WHERE nspname = 'lapi4_benchmarks'") == none)
    "postgres: a missing read-only partition is refused, never created by the read-only role"
  discard <| adminTry url ["DROP OWNED BY lapi4_reader", "DROP ROLE IF EXISTS lapi4_reader"]

/-! ### Live: an app with accounts -/

def accountsSchema : String := "lapi4_accounts"
def accounts (table : String) : String := s!"\"{accountsSchema}\".\"{table}\""
def partyEntity : String := Model.Invalidation.entityName Party

/-- Cookies a reply sets, as one `Cookie` header value. -/
def cookieHeader (reply : LeanApi.Test.Reply) : String :=
  "; ".intercalate ((reply.headers.filter (·.1 == "set-cookie")).map fun (_, value) => (value.splitOn ";").headD "")

open PostAppChecks in
def accountsChecks (url : String) (context : Context PostApp.Database Person) (svc : Service) : CheckM Unit := do
  let request := fun (method target : String) (headers : List (String × String)) (body : String) =>
    (LeanApi.Test.request svc method target headers body : IO LeanApi.Test.Reply)
  -- Sign-up in token mode: one prepared KDF run, the session row in the same transaction.
  let before ← runs context
  let asha ← request "POST" "/sign-up" tokenAccept (signUpBody "Asha" "asha@example.com")
  expect (asha.status == 200 && jat (ok asha) ["profile"] == (1 : Nat) && (setCookies asha).isEmpty)
    s!"postgres sign-up: token reply, profile ref 1, no cookie ({asha.status} {asha.body})"
  expect ((← runs context) == before + 1) "postgres sign-up: one KDF run, prepared before the transaction"
  expect ((← count url (accounts "session")) == 1) "postgres sign-up: the session row was inserted"
  let some ashaToken := strOf (jat (ok asha) ["token"]) | do expect false "sign-up token"; return
  let ben ← request "POST" "/sign-up" tokenAccept (signUpBody "Ben" "ben@example.com")
  let some benToken := strOf (jat (ok ben) ["token"]) | do expect false "second sign-up token"; return
  expect ((← request "POST" "/sign-up" [] (signUpBody "Cleo" "cleo@example.com")).status == 403)
    "postgres: cookie-mode sign-up without Origin is refused before any KDF work"
  let taken ← request "POST" "/sign-up" tokenAccept (signUpBody "Not Asha" "ASHA@example.com")
  expect (taken.status == 422 && taken.body == "{\"error\":\"emailTaken\"}") "postgres: duplicate email is a domain error"
  expect ((← count url (accounts "person")) == 2 && (← count url (accounts "credential")) == 2 &&
    (← count url (accounts "session")) == 2) "postgres: a refused sign-up writes nothing"
  -- Decision 2: an unknown email and a wrong password: same bytes, same KDF work.
  let r0 ← runs context
  let t0 ← IO.monoMsNow
  let unknown ← request "POST" "/sign-in" tokenAccept (signInBody "nobody@example.com" password)
  let t1 ← IO.monoMsNow
  let r1 ← runs context
  let wrong ← request "POST" "/sign-in" tokenAccept (signInBody "asha@example.com" "wrong password but long")
  let t2 ← IO.monoMsNow
  let r2 ← runs context
  expect (unknown.status == 422 && unknown.body == wrong.body && unknown.status == wrong.status &&
    unknown.body == "{\"error\":\"wrongEmailOrPassword\"}") "postgres: unknown email and wrong password, identical bytes"
  expect (r1 == r0 + 1 && r2 == r1 + 1) "postgres: one KDF run each (the dummy hash for the unknown account)"
  IO.println s!"postgres timing: unknown email {t1 - t0} ms, wrong password {t2 - t1} ms"
  expect ((t1 - t0) * 4 ≥ (t2 - t1) && (t2 - t1) * 4 ≥ (t1 - t0)) "postgres: comparable sign-in time (within 4x)"
  expect ((← count url (accounts "session")) == 2) "postgres: a refused sign-in starts no session"
  -- Sign-in rotates the presented session.
  let rotated ← request "POST" "/sign-in" (tokenAccept ++ bearerAuth benToken) (signInBody "ben@example.com" password)
  let some benNext := strOf (jat (ok rotated) ["token"]) | do expect false "token sign-in"; return
  expect ((← count url (accounts "session") "revoked <> 0") == 1) "postgres: the presented session was revoked"
  -- Cookie sign-in: two cookies and the CSRF header; the token never appears in the body.
  let browser ← request "POST" "/sign-in" [("Origin", PostAppChecks.origin)] (signInBody "asha@example.com" password)
  expect (browser.status == 200 && browser.body == "{\"ok\":1}" && (setCookies browser).length == 2)
    "postgres cookie sign-in: {\"ok\":1}, session and CSRF cookies"
  let cookie := cookieHeader browser
  let csrf := (browser.header? "x-leanapp-auth-csrf").getD ""
  -- Commands with a `SignedIn` actor.
  let partyBody := fun (date : String) => obj [("title", .str "Housewarming"), ("description", .str "Bring a plant"),
    ("date", .str date), ("guestList", .str "everyone")]
  let party ← request "POST" "/parties" (bearerAuth ashaToken) (partyBody "1970-01-01T00:08:20Z")
  expect (party.status == 200 && party.body == "{\"ok\":1}") "postgres hostParty with bearer: {\"ok\":1}"
  expect ((← request "POST" "/parties/1/rsvp" (bearerAuth benToken) "").status == 401) "postgres: rotated session refused"
  let past ← request "POST" "/parties" (bearerAuth ashaToken) (partyBody "1970-01-01T00:00:50Z")
  expect (past.status == 422 && past.body == "{\"error\":\"dateInPast\"}") "postgres: Clock.now + require: dateInPast"
  let anonymous ← request "POST" "/parties/1/rsvp" [] ""
  expect (anonymous.status == 401 && anonymous.body == "{\"error\":\"unauthorized\"}") "postgres: no credential is 401"
  -- Cookie mutations need the exact Origin and the CSRF token.
  let noCsrf ← request "POST" "/parties" [("Cookie", cookie), ("Origin", PostAppChecks.origin)] (partyBody "1970-01-01T00:10:00Z")
  expect (noCsrf.status == 403) s!"postgres: a cookie mutation without CSRF is refused ({noCsrf.status})"
  let crossSite ← request "POST" "/parties" [("Cookie", cookie), ("Origin", "https://evil.example"),
    ("x-csrf-token", csrf)] (partyBody "1970-01-01T00:10:00Z")
  expect (crossSite.status == 403) "postgres: a cookie mutation from another Origin is refused"
  let withCsrf ← request "POST" "/parties" [("Cookie", cookie), ("Origin", PostAppChecks.origin), ("x-csrf-token", csrf)]
    (partyBody "1970-01-01T00:10:00Z")
  expect (withCsrf.status == 200 && withCsrf.body == "{\"ok\":2}") s!"postgres: cookie + Origin + CSRF mutation ({withCsrf.status} {withCsrf.body})"
  let rsvp ← request "POST" "/parties/1/rsvp" (bearerAuth benNext) ""
  expect (rsvp.status == 200 && rsvp.body == "{\"ok\":null}") "postgres rsvp with the rotated bearer"
  expect ((← request "POST" "/parties/1/rsvp" (bearerAuth benNext) "").status == 200 &&
    (← count url (accounts "rsvp")) == 1) "postgres: the second RSVP's conflict is a value"
  expect ((← request "POST" "/parties/9/rsvp" (bearerAuth benNext) "").body == "{\"error\":\"notFound\"}") "postgres rsvp: notFound"
  -- Queries with `Option SignedIn`: the native join, visibility by viewer.
  let page ← request "GET" "/parties/1" [] ""
  expect (page.status == 200 && page.body ==
    "{\"ok\":{\"date\":\"1970-01-01T00:08:20Z\",\"description\":\"Bring a plant\",\"guests\":{\"tag\":\"visible\",\"value\":{\"guests\":[{\"name\":\"Ben\"}]}},\"title\":\"Housewarming\"}}")
    s!"postgres getParty: the native guest join ({page.body})"
  expect ((← request "GET" "/parties/1" (bearerAuth "short") "").status == 401) "postgres getParty: an invalid bearer is 401"
  expect ((← request "GET" "/parties/1/title" [] "").body == "{\"ok\":\"Housewarming\"}") "postgres GET ReadOp, anonymous Option SignedIn"
  let edit ← request "POST" "/parties/1/edit" (bearerAuth ashaToken)
    (obj [("changes", .mkObj [("title", .str "Garden party"), ("description", .str "Bring a plant"),
      ("guestList", .str "hostOnly")])])
  expect (edit.status == 200) "postgres edit with Party.Changes"
  let hidden ← request "GET" "/parties/1" (bearerAuth benNext) ""
  expect ((hidden.body.splitOn "\"hidden\"").length == 2 && (hidden.body.splitOn "Ben").length == 1)
    "postgres hostOnly: an attendee sees `hidden`"
  expect (((← request "GET" "/parties/1" (bearerAuth ashaToken) "").body.splitOn "\"Ben\"").length == 2)
    "postgres hostOnly: the host sees the guest names"
  let notHost ← request "POST" "/parties/1/title" (bearerAuth benNext) (obj [("title", .str "Mine")])
  expect (notHost.status == 422 && notHost.body == "{\"error\":\"notHost\"}") "postgres retitle: notHost"
  expect ((← request "POST" "/parties/1/title" (bearerAuth ashaToken) (obj [("title", .str "Picnic")])).status == 200 &&
    (← request "GET" "/parties/1/title" [] "").body == "{\"ok\":\"Picnic\"}") "postgres retitle by the host"
  expect ((← request "GET" "/party-count" [] "").body == "{\"ok\":2}") "postgres partyCount"
  -- Decision 8: cancelling a party deletes its RSVPs.
  discard <| request "POST" "/parties/2/rsvp" (bearerAuth benNext) ""
  expect ((← request "POST" "/parties/2/cancel" (bearerAuth benNext) "").body == "{\"error\":\"notHost\"}") "postgres cancel: notHost"
  expect ((← request "POST" "/parties/2/cancel" (bearerAuth ashaToken) "").body == "{\"ok\":null}") "postgres cancel by the host"
  expect ((← count url (accounts "rsvp") "party = 2") == 0 && (← count url (accounts "person")) == 2)
    "postgres: the cascade removed its RSVPs, people stay"
  let both ← request "POST" "/parties/1/rsvp" (bearerAuth benNext ++ [("Cookie", "leanapp_session=" ++ String.ofList (List.replicate 43 'A'))]) ""
  expect (both.status == 400 && both.header? "x-leanapp-error" == some "auth.ambiguous_credentials") "postgres: cookie and bearer is 400"
  -- Invalidations for a signed-in client only.
  let anon ← request "GET" s!"/_lean/events?entities={partyEntity}" [("accept", "text/event-stream")] ""
  expect (anon.status == 401) "postgres: private entity revisions need a session"
  let announced ← IO.mkRef false
  observe svc s!"/_lean/events?entities={partyEntity}" (bearerAuth ashaToken) (invalidated partyEntity) do
    let reply ← request "POST" "/parties" (bearerAuth ashaToken) (partyBody "1970-01-01T00:12:00Z")
    announced.set (reply.status == 200)
  expect (← announced.get) "postgres: a signed-in client observes the commit on /_lean/events"
  -- Sign-up is atomic: a session insert that fails after the person and credential rows rolls
  -- both back, and sets no cookie.
  let people ← count url (accounts "person")
  admin url [s!"ALTER TABLE {accounts "session"} RENAME TO session_hold"]
  let failed ← request "POST" "/sign-up" [("Origin", PostAppChecks.origin)] (signUpBody "Dev" "dev@example.com")
  admin url [s!"ALTER TABLE \"{accountsSchema}\".session_hold RENAME TO session"]
  expect ((failed.status == 500 || failed.status == 503) && (setCookies failed).isEmpty)
    s!"postgres: a late session failure is a framework failure with no cookie ({failed.status})"
  expect ((← count url (accounts "person") "email = 'dev@example.com'") == 0 &&
    (← count url (accounts "person")) == people) "postgres sign-up atomic: no person or credential left"
  -- Afterwards the same sign-up succeeds.
  let retried ← request "POST" "/sign-up" tokenAccept (signUpBody "Dev" "dev@example.com")
  expect (retried.status == 200) "postgres: sign-up succeeds once the session table is back"

def liveAccounts (url : String) : CheckM Unit := do
  let directory : System.FilePath := ".lake/test-db" / s!"pg-accounts-{← Tokens.generate}"
  IO.FS.createDirAll directory
  IO.FS.writeFile (directory / "clock") "100"
  admin url [s!"DROP SCHEMA IF EXISTS \"{accountsSchema}\" CASCADE"]
  let config : AppConfig := { postgresUrl := some url, clockFile := some (directory / "clock") }
  let postgres : PostgresConfig :=
    { schema := some accountsSchema, authenticatedEntities := [partyEntity], drainTimeoutMs := 5000 }
  let ((), results) ← PostApp.withPostgres config postgres fun context svc => (accountsChecks url context svc).run {}
  merge results
  expect ((← placement url "session") == some accountsSchema) "postgres: the app's tables live in its schema"
  IO.FS.removeDirAll directory

/-! ### Live: shutdown -/

/-- `drainPostgresPool` waits for checked-out connections, and reports a timeout. -/
def liveDrain (url : String) : CheckM Unit := do
  let hold := fun (ms : Nat) => do
    let pool ← pgExpect "drain pool" (← Postgres.Pool.newFromUrl url 2)
    let entered ← IO.Promise.new (α := Unit)
    let task ← IO.asTask (prio := .dedicated) (pool.withConn (do
      liftM (m := IO) (entered.resolve ())
      liftM (m := IO) (IO.sleep ms.toUInt32)))
    discard <| IO.wait entered.result?
    return (pool, task)
  let (pool, task) ← hold 300
  let start ← IO.monoMsNow
  let drained ← drainPostgresPool pool 5000
  let waited := (← IO.monoMsNow) - start
  discard <| IO.wait task
  expect (drained && waited ≥ 200 && (← pool.isClosed)) s!"postgres drain: waits for a checked-out connection ({waited} ms)"
  let (pool, task) ← hold 1500
  let drained ← drainPostgresPool pool 100
  discard <| IO.wait task
  expect (!drained && (← pool.isClosed)) "postgres drain: a deadline reports an incomplete drain and still closes"

/-- `leanapi_native_checks postgres serve`: the partitioned app's executable on PostgreSQL. -/
def serve : IO UInt32 := PgParity.app.mainPostgres [] {} partitionConfig

/-- The executable end to end: the startup gate, a request over TCP, then SIGTERM and a
graceful drain (transport, request pool, SSE producers, connection pool), exit 0. -/
def liveServe (url : String) : CheckM Unit := do
  dropPartitions url
  PostgresServer.verify PgParity.Database url partitionConfig
  seedPostgres url
  let port := 18287
  let exe ← IO.appPath
  let env := #[("LEANAPP_POSTGRES_URL", some url), ("LEANAPP_PORT", some (toString port)), ("LEANDB_PG_URL", none)]
  let child ← IO.Process.spawn
    { cmd := exe.toString, args := #["postgres", "serve"], env, stdout := .null, stderr := .piped }
  let lines ← IO.mkRef (#[] : Array String)
  let reader ← IO.asTask (prio := .dedicated) do
    repeat
      let line ← child.stderr.getLine
      if line.isEmpty then break
      lines.modify (·.push line.trimAscii.toString)
  let ready ← (do
    for _ in [0:400] do
      if (← lines.get).any (fun line => (line.splitOn "leanapi.ready").length > 1) then return true
      IO.sleep 25
    return false : IO Bool)
  expect ready "postgres serve: the executable passed its startup gate and listens"
  let curl ← IO.Process.output { cmd := "curl", args := #["-s", "-w", " %{http_code}",
    s!"http://127.0.0.1:{port}/kernels/gemm-fp8"] }
  expect (curl.stdout == "{\"ok\":{\"tag\":\"some\",\"value\":{\"family\":\"gemm\",\"slug\":\"gemm-fp8\",\"title\":\"FP8 GEMM\"}}} 200")
    s!"postgres serve: a request over TCP ({curl.stdout})"
  discard <| IO.Process.output { cmd := "kill", args := #["-TERM", toString child.pid] }
  let code ← child.wait
  discard <| IO.wait reader
  let log := "\n".intercalate (← lines.get).toList
  let saw := fun (event : String) => (log.splitOn event).length > 1
  expect (code == 0) s!"postgres serve: exit 0 after SIGTERM (got {code})"
  expect (saw "leanapi.draining" && saw "leanapi.stopped" && saw "leanapi.drained" && saw "leanapi.sse.drained")
    s!"postgres serve: graceful drain logged ({log})"
  expect (!saw "leanapi.postgres.drained") "postgres serve: the connection pool drained in time"

/-! ### Entry point -/

def postgresUrl? : IO (Option String) := do
  if let some url ← IO.getEnv "LEANDB_PG_URL" then return some url
  IO.getEnv "LEANAPI_TEST_PG_URL"

def run : IO UInt32 := do
  let (_, results) ← (do
    offline
    match ← postgresUrl? with
    | none => IO.println "postgres parity: offline checks only (set LEANDB_PG_URL for the live checks)"
    | some url =>
      liveAccounts url
      livePartitions url
      liveReadOnlyRole url
      liveDrain url
      liveServe url
      -- Leave nothing behind.
      admin url [s!"DROP SCHEMA IF EXISTS \"{accountsSchema}\" CASCADE"]
      dropPartitions url
    : CheckM Unit).run {}
  for failure in results.failed do IO.eprintln s!"FAIL: {failure}"
  IO.println s!"PostgreSQL parity checks: {results.passed} passed, {results.failed.length} failed"
  return if results.failed.isEmpty then 0 else 1

end PgParityChecks
