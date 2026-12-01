/- The golden spec's published surface (`TestsCore/GoldenApi.lean`) served natively over HTTP and
   SQLite by `app% … authentication := gateway Viewer` (THE-286, LAPI-3): query parameters by
   name with defaults and closed enums, `v2.` cursor tokens, decode errors as `400`, public
   cache policies (ETag validators over the base and joined entities, `max-age` for
   `.publicRevalidate`), owner isolation through the gateway subject, `401` for a missing or
   forged identity, and `503 storage.version_ahead` for a row a newer binary wrote. -/
import LeanApi.Native
import LeanApi.Runtime.TestClient
import TestsCore.GoldenApi

namespace GoldenViews
open LeanDb.Model LeanApi.Core

/-- An unpublished writer (the seeder's twin for user data): a run owned by `viewer`. -/
def seedRun (viewer : Viewer) (source : String) : Op Empty (Ref AppData.UserRun) := do
  let now ← Clock.now
  AppData.UserRun.insert
    { owner := viewer.subject, hardware := .H200, dsl := .cuda, source,
      output := .store { status := .verified, simulatorSha := "abc123", cycles := 7 }, createdAt := now }

derive_operation seedEvidence
derive_operation seedRun

end GoldenViews

/-- The engine `SimulateKernel` calls (`app%` requires one for every capability an api uses):
one progress frame, then a deterministic profile. -/
instance : LeanApi.Native.ExternalImpl GoldenViews.SimEngine where
  run draft progress := do
    discard <| progress.emit .compiling
    return .ok { status := .verified, simulatorSha := "engine", cycles := draft.source.length }

-- `.authenticated`/`.ownerOnly` need an app that authenticates: reported at `app%`.
/--
error: "/views/run/:id" is published .ownerOnly by GoldenViews.api, but app% GoldenViews.anonymous has no `authentication :=`, so no caller is ever signed in. Add `authentication := gateway A` (an `ExternalPrincipal` A) or `authentication := P with C`.
-/
#guard_msgs in
app% GoldenViews.anonymous where
  api := GoldenViews.api

app% GoldenViews.server where
  authentication := gateway GoldenViews.Viewer
  api := GoldenViews.api

namespace PublishViews
open Lean LeanApi LeanApi.Native LeanApi.Core LeanDb Ontology GoldenViews

private def check (value : Bool) (label : String) : IO Unit :=
  unless value do throw (IO.userError ("FAIL: " ++ label))
private def must (value : Except E A) : IO A := match value with
  | .ok value => pure value
  | .error _ => throw (IO.userError "FAIL: fixture setup")

abbrev R := LeanApi.Native.resources server.Database

private def execute (conn : LeanDb.Conn) (flow : {Scope : Type} → LeanApi.Core.Flow .command Scope E A R) :
    IO (Contract.CallResult A E) := do
  must (← must (← DbM.run conn (Txn.runPrepared (pure ({now := 1000} : LeanApi.Env)) (fun env => do
    match ← LeanApi.Core.Flow.run (LeanApi.Native.commandAlgebra env) flow with
    | .ok value => return value
    | .error error => Txn.throw (.domain error)))))

private def actor (user : String) : IO Viewer :=
  match ExternalPrincipal.trusted (Trusted.verifiedClaims (Trusted.subject (Tokens.digest user))
      [("allowed", "true"), ("emailVerified", "true")]) with
  | some viewer => pure viewer
  | none => throw (IO.userError "FAIL: claims")

private def gateway : GatewayConfig :=
  { secret := "gateway-secret"
    claimHeaders := [("allowed", "x-gateway-allowed"), ("emailVerified", "x-gateway-email-verified")] }

/-- What the gateway forwards for a signed-in user. -/
private def signedIn (user : String) (secret : String := "gateway-secret") : List (String × String) :=
  [("x-gateway-secret", secret), ("x-gateway-user", user),
   ("x-gateway-allowed", "true"), ("x-gateway-email-verified", "true")]

private def ok (reply : Test.Reply) : IO Json := do
  let some json := reply.json? | throw (IO.userError s!"FAIL: not JSON: {reply.body}")
  must (json.getObjVal? "ok")

/-- An `Option` output that is `none`, in the `{"ok": …}` envelope. -/
private def noRow : String := "{\"ok\":{\"tag\":\"none\"}}"

private def errorCode (reply : Test.Reply) : Option String := reply.header? "x-leanapp-error"

/-- A page of `VerifiedBenchmarks`, decoded with the endpoint's own output codec. -/
private def benchmarks (reply : Test.Reply) : IO (LeanDb.Model.PageResult VerifiedBenchmarks) := do
  let payload ← ok reply
  must ((Wire.codec (α := LeanDb.Model.PageResult VerifiedBenchmarks)).decode payload)

def run : IO Unit := do
  let token ← Tokens.generate
  IO.FS.createDirAll ".lake/test-db"
  let path := s!".lake/test-db/publish-views-{token}.sqlite"
  -- Seed: the unpublished writers fill the evidence partition and one user's run.
  let asha ← actor "asha"
  let dc ← DbConns.open path (IsSchema.specs server.Database) 1
  let (kernels, ashaRun) ← try
      let kernels ← must (← execute dc.writer.conn
        (seedEvidence.bodyWithResources (seedEvidence.Requirements.infer (resources := R)) () ()))
      let ashaRun ← must (← execute dc.writer.conn
        (seedRun.bodyWithResources (seedRun.Requirements.infer (resources := R)) asha ⟨"kernel"⟩))
      pure (kernels, ashaRun)
    finally dc.close
  -- A revision source for the ETag validators (PostgreSQL supplies its own).
  let revision ← IO.mkRef 1
  let asked ← IO.mkRef ([] : List String)
  let revisions : LeanApi.Http.RevisionSource :=
    { cacheNamespace := "publish-views"
      read := fun names => do
        asked.modify (· ++ names)
        let value ← revision.get
        return some (names.map (·, value)) }
  let app : GatewayApp server.Database Viewer := { server with http := fun _ => { revisions := some revisions } }
  app.withService { database := path } gateway fun service => do
    -- `.public` `.cursor` view: the filter by name, the defaults for the rest.
    let page ← Test.get service "/views/benchmarks?hardware=H200"
    let rows ← benchmarks page
    check (page.status == 200 && rows.rows.size == 2) "benchmarks: two verified H200 rows"
    check (rows.rows.map (·.slug) == #["rmsnorm-a", "gemm-b"] &&
      rows.rows.map (fun row => row.errorPct.map (·.raw)) == #[some (-430), some 500] &&
      rows.totalCount == some 2) s!"benchmarks: joined, derived and counted: {page.body}"
    check (page.header? "cache-control" == some "public, max-age=0") "benchmarks: public cache policy"
    let some tag := page.header? "etag" | throw (IO.userError "FAIL: benchmarks has no ETag")
    check ((← asked.get).contains "GoldenViews.Benchmarks.Kernel" && (← asked.get).contains "GoldenViews.Benchmarks.KernelRun")
      "the validator covers the base and the joined entity"
    let again ← Test.get service "/views/benchmarks?hardware=H200" [("if-none-match", tag)]
    check (again.status == 304 && again.body.isEmpty) "benchmarks: conditional GET is 304"
    revision.set 2
    check ((← Test.get service "/views/benchmarks?hardware=H200" [("if-none-match", tag)]).status == 200)
      "a new revision of a read entity invalidates the validator"
    -- Keyset pages over the URL: `limit`, then the `v2.` cursor token.
    let first ← Test.get service "/views/benchmarks?hardware=H200&limit=1"
    let some cursor := ((← benchmarks first).nextCursor).map (·.toToken)
      | throw (IO.userError s!"FAIL: no nextCursor: {first.body}")
    check (cursor.startsWith "v2." && first.body.contains cursor) "cursor tokens are v2, in the reply"
    let next ← Test.get service s!"/views/benchmarks?hardware=H200&limit=1&cursor={Url.percentEncode cursor}"
    check (next.status == 200 && next.body.contains "gemm-b" && !next.body.contains "rmsnorm-a") "the cursor resumes"
    let sorted ← Test.get service "/views/benchmarks?hardware=H200&order=actualNs&dir=desc"
    check (sorted.status == 200 && ((sorted.body.splitOn "gemm-b")[0]!.length < (sorted.body.splitOn "rmsnorm-a")[0]!.length))
      "order and direction by name"
    -- Bad parameters are decode errors (`400`), never domain errors.
    for (target, why) in [("/views/benchmarks", "missing required filter"),
        ("/views/benchmarks?hardware=A100", "unknown enum value"),
        ("/views/benchmarks?hardware=H200&cursor=v9.garbage", "malformed cursor"),
        ("/views/benchmarks?hardware=H200&order=title", "undeclared order column"),
        ("/views/benchmarks?hardware=H200&limit=-1", "invalid limit"),
        ("/views/benchmarks?hardware=H200&owner=x", "unknown parameter")] do
      let reply ← Test.get service target
      check (reply.status == 400) s!"{why}: {reply.status} {reply.body}"
    -- An optional enum filter.
    let catalog ← Test.get service "/views/kernels"
    let gemms ← Test.get service "/views/kernels?family=gemm"
    check (catalog.status == 200 && catalog.body.contains "rmsnorm-a" && catalog.body.contains "gemm-b" &&
      !catalog.body.contains "hidden-c") "catalog: published kernels"
    check (gemms.status == 200 && gemms.body.contains "gemm-b" && !gemms.body.contains "rmsnorm-a") "catalog: family"
    -- A path-bound filter, two joins, and `(cache := .publicRevalidate 300)`.
    let detail ← Test.get service s!"/views/kernel/{kernels.rmsnorm.key}"
    check (detail.status == 200 && detail.body.contains "\"simulatorSha\":\"abc123\"" &&
      detail.header? "cache-control" == some "public, max-age=300, stale-while-revalidate=60" &&
      (detail.header? "etag").isNone) "detail: two joins, revalidate policy"
    -- `.byKey` behind `where`: a hidden row is `none`, like a missing one.
    let seed ← Test.get service "/views/seed/rmsnorm-a"
    check (seed.status == 200 && seed.body.contains "\"sourceCode\":\"// rmsnorm-a\"") "seed: a playground kernel"
    for slug in ["gemm-b", "hidden-c", "missing"] do
      let hidden ← Test.get service s!"/views/seed/{slug}"
      check (hidden.status == 200 && hidden.body == noRow) s!"seed: {slug} reads as none: {hidden.body}"
    -- `.ownerOnly`: the owner argument is the gateway subject.
    let target := s!"/views/run/{ashaRun.key}"
    let mine ← Test.get service target (signedIn "asha")
    check (mine.status == 200 && mine.body.contains "\"source\":\"kernel\"" &&
      mine.header? "cache-control" == some "private, no-store" && (mine.header? "etag").isNone)
      s!"owner reads their run, privately: {mine.status} {mine.headers} {mine.body}"
    let theirs ← Test.get service target (signedIn "ben")
    check (theirs.status == 200 && theirs.body == noRow) s!"another owner's run reads as none: {theirs.body}"
    check ((← Test.get service target).status == 401) "anonymous: 401"
    check ((← Test.get service target (signedIn "asha" "wrong")).status == 401) "a forged gateway secret: 401"
    check ((← Test.get service target [("x-gateway-user", "asha")]).status == 401) "a user header without the secret: 401"
    -- `.authenticated` commands: the actor comes from the gateway only.
    let draft := Json.mkObj [("hardware", .str "H200"), ("dsl", .str "cuda"), ("source", .str "k")]
    let anonymous ← Test.postJson service "/runs" (.mkObj [("draft", draft)])
    check (anonymous.status == 401) "SimulateKernel without identity: 401"
    let early ← Test.postJson service "/runs" (.mkObj [("draft", draft)]) (signedIn "ben")
    check (early.status == 422 && early.body.contains "tosRequired") "SimulateKernel before the ToS: tosRequired"
    let accepted ← Test.postJson service "/tos" (.mkObj [("version", .str currentTos)]) (signedIn "ben")
    check (accepted.status == 200) s!"AcceptTos as the gateway user: {accepted.status} {accepted.body}"
    -- Three phases (THE-288): the snapshot reads, the engine outside the writer, the write.
    let simulated ← Test.postJson service "/runs" (.mkObj [("draft", draft)]) (signedIn "ben")
    check (simulated.status == 200 && simulated.body.contains "\"simulatorSha\":\"engine\"" &&
      simulated.header? "vary" == some "Accept")
      s!"SimulateKernel runs the engine and records the run: {simulated.status} {simulated.body}"
    -- The manifest lists the views as GET routes with their query parameters.
    let manifest ← Test.get service "/api/manifest"
    check (manifest.body.contains "\"path\":\"/views/benchmarks\"" && manifest.body.contains "\"queryParams\"")
      "manifest describes the published views"
  -- A row a newer binary wrote (an unknown `deriving Versioned` tag): 503, never 500.
  let dc ← DbConns.open path (IsSchema.specs server.Database) 1
  try
    let some table := (IsSchema.specs server.Database).find? (·.name.endsWith "user_run")
      | throw (IO.userError "FAIL: no user_run table")
    let rowId := ashaRun.key.toInt!
    must (← DbM.run dc.writer.conn (LeanDb.untrackedSqlite fun db => do
      let stmt ← db.prepare s!"UPDATE {LeanDb.quoteIdent table.name} SET \"output\" = ? WHERE id = ?"
      stmt.bindText 1 "{\"tag\":\"v9\",\"value\":{\"output\":{}}}"
      stmt.bindInt64 2 rowId.toInt64
      stmt.exec))
  finally dc.close
  app.withService { database := path } gateway fun service => do
    let ahead ← Test.get service s!"/views/run/{ashaRun.key}" (signedIn "asha")
    check (ahead.status == 503 && errorCode ahead == some "storage.version_ahead" &&
      ahead.header? "retry-after" == some "1") s!"a version-ahead row: {ahead.status} {ahead.headers}"
  IO.FS.removeFile path
  IO.println "PASS published views over HTTP: query params by name, cursors, 400s, ETag over joins, revalidate, .byKey, owner isolation via the gateway, 401s, SimulateKernel through its engine, 503 storage.version_ahead"

end PublishViews
