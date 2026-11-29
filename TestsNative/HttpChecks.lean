import TestsNative.ContractFixture
import TestsNative.HttpWire

namespace HttpChecks

open Lean LeanApi LeanApi.Core LeanApi.Native LeanDb Ontology Contract

def publishedRead : ReadOp Empty Nat := pure 7
derive_operation publishedRead

inductive Phase where
  | queued
  | executing
  deriving LeanDb.Model.Domain

private def runContracts : IO Unit := do
  let codecs ← Checks.must Contract.Http.codecs
  let operation ← Checks.must Checks.operation
  let projections ← IO.mkRef 0
  let revision ← IO.mkRef 1
  let revisions : LeanApi.Http.RevisionSource :=
    { cacheNamespace := "http-fixture"
      read := fun names => do
        let value ← revision.get
        return some (names.map (·, value)) }
  let query := TrustedAdapter.cachedQueryAt (s := Checks.Database) codecs publishedRead.operation
    (fun _ _ => pure (.ok 7)) (fun _ => 422) { method := .get, path := "/snapshot" }
    (.publicETag) ["Item"]
  let command := TrustedAdapter.commandWithProgressAt codecs operation Phase
    (fun _ label progress => do
      unless ← progress.emit .queued do return .error .cancelled
      unless ← progress.emit .executing do return .error .cancelled
      return .ok label)
    (fun env req _ label => Checks.command env req label) (fun _ => 409) { path := "/progress" }
  let .ok app := Application.create [query, command]
    | throw (IO.userError "invalid HTTP fixture application")
  let execute : Published.Executor Checks.Database := fun dc fresh {effect} run => do
    if effect == .reads then projections.modify (· + 1)
    DbProg.execWithEnv dc fresh run
  let token ← Tokens.generate
  IO.FS.createDirAll ".lake/test-db"
  let dc ← DbConns.open s!".lake/test-db/http-{token}.sqlite" (IsSchema.specs Checks.Database) 1
  try
    let service := app.service dc (fresh := pure { now := 7 }) (execute := execute)
      (http := { revisions := some revisions })
    let first ← Test.get service "/snapshot"
    let some tag := first.header? "etag" | throw (IO.userError "snapshot is missing its ETag")
    Checks.check (first.status == 200 && first.header? "cache-control" == some "public, max-age=0" &&
      tag.startsWith "W/\"") "public snapshot carries a weak validator"
    let strong := (tag.drop 2).toString
    let cached ← Test.get service "/snapshot" [("if-none-match", "\"different\", " ++ strong)]
    Checks.check (cached.status == 304 && cached.body.isEmpty && cached.header? "etag" == some tag &&
      cached.header? "cache-control" == first.header? "cache-control" && (← projections.get) == 1)
      "matching If-None-Match yields an empty 304 before the projection"
    let head ← Test.request service "HEAD" "/snapshot" [("if-none-match", tag)]
    Checks.check (head.status == 304 && head.body.isEmpty && (← projections.get) == 1)
      "conditional HEAD shares the GET validator"
    revision.set 2
    let changed ← Test.get service "/snapshot" [("if-none-match", tag)]
    Checks.check (changed.status == 200 && changed.header? "etag" != some tag && (← projections.get) == 2)
      "new committed revision invalidates the validator"
    let cold ← Test.get (app.service dc) "/snapshot"
    Checks.check (cold.status == 200 && cold.header? "etag" == none &&
      cold.header? "cache-control" == some "private, no-store") "missing revision source is private"

    let post := fun label accept =>
      Test.postJson service "/progress" (operation.inputCodec.encode label) [("accept", accept)]
    let streamed ← post "streamed" "text/event-stream, application/json"
    let buffered ← post "buffered" "application/json"
    let refused ← post "abort" "text/event-stream"
    Checks.check (streamed.status == 200 && streamed.header? "vary" == some "Accept" &&
      streamed.header? "content-type" == some "text/event-stream" &&
      (streamed.body.splitOn "event: progress").length == 3 &&
      (streamed.body.splitOn "event: result").length == 2) "typed command streams progress and success"
    Checks.check (buffered.status == 200 && buffered.header? "content-type" == some "application/json" &&
      buffered.header? "cache-control" == some "private, no-store" &&
      buffered.body == "{\"ok\":9007199254741000}") "JSON clients keep the buffered contract"
    Checks.check (refused.status == 200 && (refused.body.splitOn "event: error").length == 2 &&
      (refused.body.splitOn "\"denied\"").length == 2 && (refused.body.splitOn "event: result").length == 1)
      "domain failure is the terminal error"
    let count ← Checks.must (← DbM.run dc.writer.conn (Read.run (Read.count (Query.from Checks.Item (s := Checks.Database)))))
    Checks.check (count.toOption == some 2) "streamed domain failure rolls back the writer"
  finally dc.close

def run : IO Unit := do
  HttpWireChecks.run
  runContracts
  IO.println "PASS: conditional HTTP and typed command progress"

end HttpChecks

namespace HttpCacheDefaults
open LeanApi.Core LeanDb.Model

structure Entry where
  title : String
  deriving Entity

def privateSnapshot : ReadOp Empty Nat := do
  let entries ← Entry.select
  return entries.length

def publicSnapshot : ReadOp Empty Nat := pure 7

def api : Api := [
  get "/private" privateSnapshot,
  get "/public" publicSnapshot
]

instance : QueryCache publicSnapshot.operation where
  policy := .publicRevalidate 30

end HttpCacheDefaults

app% HttpCacheDefaults.app where api := HttpCacheDefaults.api

#guard
  match Contract.Http.codecs with
  | .error _ => false
  | .ok codecs => match HttpCacheDefaults.app.build codecs with
    | .error _ => false
    | .ok app =>
      app.publications.map (·.cachePolicy) ==
        [LeanApi.Core.CachePolicy.privateNoStore, .publicRevalidate 30]
