import LeanApi.Native
import TestsNative.HttpWire

namespace Wave3Portable
open LeanApi.Core LeanDb.Model

structure Item where
  device : String
  rank : Nat
  label : String
  deriving Entity

constraint Item.byDeviceRank : unique (device, rank)

view% Card from Item where
  fields := [label]
  filterBy := [device : String]
  orderBy := [rank]
  defaultOrder := .asc .rank
  page := .cursor (defaultLimit := 1, maxLimit := 2)
  requireIndex := true

def cards (device : String) (dir : Option OrderDir) (cursor : Option PageCursor) :
    ReadOp Empty (PageResult Card) :=
  Card.query { device, dir := dir.getD .asc, cursor }

inductive SaveError where
  | denied
  deriving Domain

def save (device : String) (rank : Nat) (label : String) (reject : Bool) : Op SaveError Unit := do
  discard <| Item.insert { device, rank, label }
  if reject then throw .denied

def api : Api := [getQuery "/cards" cards, post "/cards" save]

instance : QueryCache cards.operation where
  policy := .publicETag

end Wave3Portable

app% Wave3Portable.app where api := Wave3Portable.api

namespace Wave3Views
open Lean LeanApi LeanApi.Native LeanDb Ontology

private def must (result : Except E A) : IO A :=
  IO.ofExcept (result.mapError fun _ => IO.userError "unexpected fixture failure")

private def check (value : Bool) (label : String) : IO Unit :=
  unless value do throw (IO.userError label)

open Std Std.Http Std.Http.Internal Std.Async in
private def observeCommit (service : Service) (entity : String) (commit : IO Unit) : IO Unit := do
  let (client, server) ← Mock.new
  let handler := Std.Http.Server.Handler.ofFn (service.handler (fun _ => pure ()))
  Async.block <| ContextAsync.run do
    let connection ← ContextAsync.async <| Std.Http.Server.serveConnection server handler
      { lingeringTimeout := 1000, generateDate := false }
    try
      let target := "/_lean/events?entities=" ++ Url.percentEncode entity
      client.send s!"GET {target} HTTP/1.1\r\nHost: test\r\nAccept: text/event-stream\r\n\r\n".toUTF8
      let hello ← HttpWireChecks.waitFor client ": connected\n\n"
      commit
      let event := Json.mkObj [("entity", .str entity), ("revision", toJson (3 : Nat))]
      discard <| HttpWireChecks.waitFor client s!"event: invalidate\ndata: {event.compress}\n\n" hello
      client.close
      await connection
    finally
      client.close
      ContextAsync.cancel .cancel

def postgres (url : String) : IO Unit := do
  let entity := Model.Invalidation.entityName Wave3Portable.Item
  let app := { Wave3Portable.app with postgresPublicEntities := [entity] }
  app.withService { postgresUrl := some url } fun service => do
    let add := fun (rank : Nat) label reject =>
      Test.postJson service "/cards" (.mkObj [
        ("device", .str "gpu"), ("rank", toJson rank), ("label", .str label), ("reject", toJson reject)])
    check ((← add 10 "first" false).status == 200) "PostgreSQL command did not commit"
    check ((← add 20 "second" false).status == 200) "PostgreSQL second command did not commit"
    let target := "/cards?device=gpu&dir=asc"
    let first ← Test.get service target
    let payload ← must ((first.json?.getD .null).getObjVal? "ok")
    let page ← must ((Wire.codec (α := Model.PageResult Wave3Portable.Card)).decode payload)
    check (first.status == 200 && page.rows.map (·.label) == #["first"]) "PostgreSQL view first page"
    let some cursor := page.nextCursor | throw (IO.userError "expected a cursor")
    let next ← Test.get service (target ++ "&cursor=" ++ cursor.toToken)
    check (next.status == 200 && next.body.contains "second") "PostgreSQL URL cursor did not resume"
    let some tag := first.header? "etag" | throw (IO.userError "PostgreSQL view cache has no ETag")
    let condition := [("if-none-match", tag)]
    check ((← Test.get service target condition).status == 304) "PostgreSQL view was not conditional"
    check ((← add 5 "rolled back" true).status == 422) "PostgreSQL command did not report domain error"
    check ((← Test.get service target condition).status == 304) "failed PostgreSQL command advanced the revision"
    let rolledBack ← Test.get service target
    check (rolledBack.body.contains "first" && !rolledBack.body.contains "rolled back")
      "failed PostgreSQL command left a projected row"
    observeCommit service entity do
      check ((← add 1 "new first" false).status == 200) "PostgreSQL command failed after rollback"
    let changed ← Test.get service target condition
    check (changed.status == 200 && changed.header? "etag" != some tag && changed.body.contains "new first")
      "committed PostgreSQL mutation did not invalidate the view"
    let denied ← Test.get service "/_lean/events?entities=unknown" [("accept", "text/event-stream")]
    check (denied.status == 401) "PostgreSQL feed exposed an entity outside its allowlist"
  IO.println "PASS: live PostgreSQL typed projection, cursor, ETag, rollback and live invalidation"

structure Asset where
  device : String
  label : String
  deriving LeanDb.Entity

instance : LeanDb.Indexes Asset := ⟨#[{ columns := #["device", "label"] }]⟩

schema% Database := Asset

view% AssetCard from Asset where
  fields := [label]
  filterBy := [device : String]
  orderBy := [label]
  defaultOrder := .asc .label
  page := .cursor (defaultLimit := 1, maxLimit := 2)
  requireIndex := true

def assets (device : String) : LeanApi.Core.ReadOp Empty (Model.PageResult AssetCard) :=
  pure { rows := #[{ label := device }], nextCursor := none }

derive_operation assets

private def query (params : AssetCard.Params) :
    Read Database (Contract.CallResult (Model.PageResult AssetCard) Empty) := do
  return (← AssetCard.query params).mapError fun _ => .protocol { code := "view.invalid" }

def sqlite : IO Unit := do
  let codecs ← must Contract.Http.codecs
  let binding := route_binding% getQuery "/assets" assets.operation
  let .ok entry := DbContractEntry.publicQuery (s := Database) codecs binding
    assets.operation.contract nofun (fun input => query { device := input.device })
    | throw (IO.userError "could not publish the proved query")
  let .ok app := DbContractApp.create [entry]
    | throw (IO.userError "could not assemble the proved API")
  let endpoint := entry.endpoint
  let _ := endpoint.prog_denote
  let _ := app.toDbApi.toApi.step_safe
  check (app.toDbApi.length == 1) "proved endpoint is missing from DbApi"
  let token ← Tokens.generate
  let path := s!".lake/test-db/db-contract-{token}.sqlite"
  IO.FS.createDirAll ".lake/test-db"
  let dc ← DbConns.open path (IsSchema.specs Database) 1
  try
    discard <| must (← DbM.run dc.writer.conn (LeanDb.insert Asset ⟨"gpu", "GPU card"⟩))
    let page : DbPageRoute Database := { path := "/assets", handler := fun preload _ => do
      let result ← must (← preload.run (query { device := "gpu" }))
      let cards ← must result
      pure (Res.html (cards.rows[0]?.map (·.label) |>.getD "no assets")) }
    let service := app.service dc [page]
    let json ← Test.get service "/assets?device=gpu" [("accept", "application/json")]
    let html ← Test.get service "/assets?device=gpu" [("accept", "text/html")]
    let ranked ← Test.get service "/assets?device=gpu" [("accept", "application/json;q=0.9, text/html;q=0.2")]
    let manifest ← Test.get service "/api/manifest"
    check (json.status == 200 && json.body.contains "GPU card" && json.header? "vary" == some "Accept")
      "proved query or variation missing"
    check (html.status == 200 && html.body == "GPU card" && html.header? "vary" == some "Accept")
      "HTML negotiation or same-pool preload failed"
    check (ranked.body == json.body) "content negotiation ignored quality weighting"
    check (manifest.json? == some app.manifest) "served and generated descriptors differ"
    let out := ".lake/db-contract-fixture"
    app.emitClient out
    let emitted ← IO.FS.readFile (out ++ "/manifest.json")
    check (emitted == app.manifest.compress) "generated client carries a different manifest"
  finally
    dc.close
    IO.FS.removeFile path
  IO.println "PASS: proved view query, same-pool HTML preload, negotiation and client emission"

def run : IO Unit := do
  sqlite
  if let some url ← IO.getEnv "LEANAPI_TEST_PG_URL" then postgres url

end Wave3Views
