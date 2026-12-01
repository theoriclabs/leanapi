import TestsNative.ExternalCapApi
import TestsNative.PostgresParity
import LeanApi.Native

/-! # External work over HTTP, in three phases (THE-288, LAPI-5)

`leanapi_native_checks external` serves the external-work apis of `ExternalCapApi.lean` (whose
domain, `SimError` included, lives in `ExternalCapDomain.lean`) with `app%` and an
`ExternalImpl SimEngine`, and checks the native three-phase runtime end to end, on SQLite always
and on PostgreSQL when `LEANDB_PG_URL` (or `LEANAPI_TEST_PG_URL`) is set:

* **Gateway app** (`authentication := gateway Viewer`, partitioned schema): authorization and
  rules before the call (the engine is never reached); `.ok` with progress frames over SSE and
  NDJSON, and buffered; `.failed (.compileFailed …)` carrying its payload over HTTP (buffered and
  as a terminal frame); `.timedOut` after `timeoutMs`; `.cancelled` when the client disconnects
  mid-stream (the engine sees `isCancelled`, nothing is written); a concurrent writer commits
  while the call is outstanding, and no database transaction is open during the call (PostgreSQL:
  `pg_stat_activity`); the write's `Clock.now` is sampled after the call; owner isolation of the
  saved run; an engine crash is a framework failure; the `.public` views.
* **Public app** (no accounts) and **accounts app** (`authentication := Member with Login`): the
  same capability, buffered and streamed.
* **The generated client**: the gateway app's executable (`external serve`) emits its client
  (`LEANAPP_EMIT_CLIENT`) and serves over TCP; `scripts/check_external_fetch.mjs` drives it with
  `LeanContract/Fetch.mjs` (SSE and NDJSON progress, payload errors, cancellation, timeout). -/

/-! ## The engine (the implementation, never the spec) -/

namespace ExtLabEngine
open ExtLab LeanApi.Core

/-- What the engine saw. -/
structure Log where
  calls : Nat := 0
  /-- Calls that observed `isCancelled` (a client gone, or a timeout). -/
  cancelled : Nat := 0
  /-- Progress frames refused after the cancel (`emit` returned `false`). -/
  dropped : Nat := 0
  deriving Inhabited

initialize log : IO.Ref Log ← IO.mkRef {}

/-- Run in the middle of a `hook` call, outside any transaction. -/
initialize duringCall : IO.Ref (IO Unit) ← IO.mkRef (pure ())

def output (draft : RunDraft) : ProfilerOutput :=
  { status := .verified, simulatorSha := "sha-" ++ draft.source, cycles := draft.source.length }

/-- The behavior is chosen by the draft's source. -/
def run (draft : RunDraft) (progress : ProgressReporter SimStage) : IO (ExternalOutcome SimEngine) := do
  log.modify fun l => { l with calls := l.calls + 1 }
  match draft.source with
  | "compile-error" =>
    discard <| progress.emit .compiling
    return .failed (EngineFailure.compileFailed "unexpected token" (some 3))
  | "refused" => return .failed (EngineFailure.refused "policy.gpu")
  | "crash" => throw (IO.userError "engine crashed")
  | "slow" =>
    discard <| progress.emit .queued
    for _ in [0:1000] do
      if ← progress.isCancelled then
        unless ← progress.emit .executing do log.modify fun l => { l with dropped := l.dropped + 1 }
        log.modify fun l => { l with cancelled := l.cancelled + 1 }
        return .cancelled
      IO.sleep 10
    return .ok (output draft)
  | "hook" =>
    discard <| progress.emit .queued
    (← duringCall.get)
    return .ok (output draft)
  | _ =>
    for stage in [SimStage.queued, .compiling, .executing, .profiling] do
      discard <| progress.emit stage
      IO.sleep 5
    return .ok (output draft)

end ExtLabEngine

instance : LeanApi.Native.ExternalImpl ExtLab.SimEngine := ⟨ExtLabEngine.run⟩

/-! ## The apps -/

app% ExtLab.server where
  authentication := gateway ExtLab.Viewer
  api := ExtLab.api

app% ExtLabPublic.server where
  api := ExtLabPublic.api

app% ExtLabMembers.server where
  authentication := ExtLabMembers.Member with ExtLabMembers.Login
  api := ExtLabMembers.api

/-! ## The checks -/

namespace ExternalCapChecks
open Lean LeanApi LeanApi.Native LeanDb Ontology
open PgParityChecks (CheckM expect merge admin scalar placement postgresUrl?)

def jsonOf (reply : LeanApi.Test.Reply) : Json := (Json.parse reply.body).toOption.getD .null
def jat (value : Json) (path : List String) : Json :=
  path.foldl (fun value key => (value.getObjVal? key).toOption.getD .null) value
def strOf (value : Json) : Option String := match value with | .str text => some text | _ => none
def obj (fields : List (String × Json)) : String := (Json.mkObj fields).compress
/-- Whether a terminal frame carries a framework `code`. -/
def hasCode (data : Json) : Bool := match data.getObjVal? "code" with | .ok _ => true | .error _ => false

def gateway : GatewayConfig :=
  { secret := "lapi5-gateway-secret"
    claimHeaders := [("allowed", "x-gateway-allowed"), ("emailVerified", "x-gateway-email-verified")] }

/-- What the gateway forwards for a signed-in user. -/
def signedIn (user : String) : List (String × String) :=
  [("x-gateway-secret", "lapi5-gateway-secret"), ("x-gateway-user", user),
   ("x-gateway-allowed", "true"), ("x-gateway-email-verified", "true")]

def draftJson (source : String) (hardware : String := "H200") : Json :=
  .mkObj [("draft", .mkObj [("hardware", .str hardware), ("dsl", .str "cuda"), ("source", .str source)])]

def sseAccept : List (String × String) := [("accept", "text/event-stream, application/json")]
def ndjsonAccept : List (String × String) := [("accept", "application/x-ndjson")]

def engineLog : IO ExtLabEngine.Log := ExtLabEngine.log.get

/-! ### Streams over the HTTP wire -/

/-- The body of a chunked response, de-chunked (ASCII bodies). -/
partial def dechunk (body : String) (acc : String := "") : String :=
  match body.splitOn "\r\n" with
  | size :: _ :: _ =>
    let hex := fun (c : Char) => if c.isDigit then c.toNat - '0'.toNat
      else if 'a' ≤ c && c ≤ 'f' then c.toNat - 'a'.toNat + 10
      else if 'A' ≤ c && c ≤ 'F' then c.toNat - 'A'.toNat + 10 else 0
    let n := size.foldl (fun n c => n * 16 + hex c) 0
    if n == 0 || size.isEmpty then acc else
    let rest := (body.drop (size.length + 2)).toString
    dechunk ((rest.drop (n + 2)).toString) (acc ++ (rest.take n).toString)
  | _ => acc

structure Frame where
  event : String
  data : Json

/-- SSE frames (`event:` / `data:` blocks), comments skipped. -/
def sseFrames (text : String) : List Frame :=
  (text.splitOn "\n\n").filterMap fun block =>
    let lines := block.splitOn "\n"
    let event := (lines.find? (·.startsWith "event: ")).map fun line => (line.drop 7).toString
    let data := (lines.find? (·.startsWith "data: ")).map fun line => (line.drop 6).toString
    match event, data.bind (Json.parse · |>.toOption) with
    | some event, some data => some { event, data }
    | _, _ => none

/-- NDJSON frames (`{"event", "data"}` lines), empty lines skipped. -/
def ndjsonFrames (text : String) : List Frame :=
  (text.splitOn "\n").filterMap fun line =>
    match Json.parse line with
    | .ok json => match json.getObjValD "event" with
      | .str event => some { event, data := json.getObjValD "data" }
      | _ => none
    | .error _ => none

/-- A streamed reply: its head and its frames. -/
structure Streamed where
  head : LeanApi.Test.Reply
  frames : List Frame
  raw : String

def Streamed.progress (s : Streamed) : List Json := (s.frames.filter (·.event == "progress")).map (·.data)
def Streamed.terminal (s : Streamed) : Option Frame := s.frames.find? (·.event != "progress")

/-- Has a whole reply arrived: a `Content-Length` body, or a chunked one up to its last chunk? -/
def complete (received : String) : Bool :=
  match received.splitOn "\r\n\r\n" with
  | head :: rest@(_ :: _) =>
    let reply := LeanApi.Test.parseReply received
    match reply.header? "content-length" >>= String.toNat? with
    | some length => ("\r\n\r\n".intercalate rest).utf8ByteSize ≥ length
    | none => (head.splitOn "chunked").length > 1 && (received.splitOn "\r\n0\r\n\r\n").length > 1
  | _ => false

open Std Std.Http Std.Http.Internal Std.Async in
/-- Read from `client` until `done` holds of what arrived. -/
def readUntil (client : Mock.Client) (done : String → Bool) : Async String := do
  let mut received := ""
  repeat
    if done received then return received
    let timeout ← Selector.sleep 4000
    let bytes ← Selectable.one #[
      .case client.getRecvChan.recvSelector pure,
      .case timeout (fun _ => throw (IO.userError s!"wire timeout: {received}"))]
    let some bytes := bytes | return received
    received := received ++ (String.fromUTF8? bytes).getD ""
  return received

open Std Std.Http Std.Http.Internal Std.Async in
/-- POST `body` to `target` with `headers` over one in-process connection; read until the whole
reply has arrived (or, with `stopAt`, until that text has), then close the connection. -/
def postStream (service : Service) (target : String) (headers : List (String × String)) (body : Json)
    (stopAt : Option String := none) : IO Streamed := do
  let (client, server) ← Mock.new
  let handler := Std.Http.Server.Handler.ofFn (service.handler (fun _ => pure ()))
  let text := body.compress
  let raw ← Async.block <| ContextAsync.run do
    let connection ← ContextAsync.async <| Std.Http.Server.serveConnection server handler
      { lingeringTimeout := 1000, generateDate := false }
    try
      let extra := String.join (headers.map fun (name, value) => s!"{name}: {value}\r\n")
      client.send (s!"POST {target} HTTP/1.1\r\nHost: test\r\nContent-Type: application/json\r\n{extra}" ++
        s!"Content-Length: {text.utf8ByteSize}\r\n\r\n{text}").toUTF8
      let received ← readUntil client fun received => match stopAt with
        | some marker => (received.splitOn marker).length > 1
        | none => complete received
      client.close
      await connection
      return received
    finally
      client.close
      ContextAsync.cancel .cancel
  let head := LeanApi.Test.parseReply raw
  let body := dechunk head.body
  let frames := if head.header? "content-type" == some "application/x-ndjson" then ndjsonFrames body else sseFrames body
  return { head, frames, raw }

/-- Wait (at most `ms`) until `ready` holds. -/
def eventually (ms : Nat) (ready : IO Bool) : IO Bool := do
  let deadline := (← IO.monoMsNow) + ms
  repeat
    if ← ready then return true
    if (← IO.monoMsNow) ≥ deadline then return false
    IO.sleep 10
  return false

def stagesOf (s : Streamed) : List Json := s.progress
def allStages : List Json := [.str "queued", .str "compiling", .str "executing", .str "profiling"]

/-! ### Shared checks of one streamed `.ok` call -/

def expectStream (label : String) (s : Streamed) (contentType : String) : CheckM Unit := do
  expect (s.head.status == 200 && s.head.header? "content-type" == some contentType &&
    s.head.header? "vary" == some "Accept" && s.head.header? "cache-control" == some "private, no-store")
    s!"{label}: a {contentType} stream ({s.head.status} {s.head.headers})"
  expect (stagesOf s == allStages) s!"{label}: four progress frames in order ({(stagesOf s).map (·.compress)})"
  match s.terminal with
  | some frame =>
    expect (frame.event == "result" && frame.data.getObjValD "status" == toJson (200 : Nat) &&
      !hasCode frame.data &&
      (jat frame.data ["body", "ok", "output", "simulatorSha"]) == .str "sha-ok")
      s!"{label}: one terminal result frame with the buffered reply ({frame.data.compress})"
  | none => expect false s!"{label}: no terminal frame ({s.raw})"

/-! ### The gateway app (both backends) -/

/-- `runs`: rows of the user-run table, read outside the app. `inTransaction`: database
transactions open on other connections right now (PostgreSQL), `none` on SQLite. -/
def gatewayChecks (backend : String) (svc : Service) (clock : System.FilePath) (runs : IO Nat)
    (inTransaction : Option (IO Nat)) : CheckM Unit := do
  let post := fun (target : String) (body : Json) (headers : List (String × String)) =>
    (LeanApi.Test.postJson svc target body headers : IO LeanApi.Test.Reply)
  -- The public view, from the read-only partition.
  let catalog ← LeanApi.Test.get svc "/views/kernels"
  expect (catalog.status == 200 && catalog.body.contains "\"gemm\"" && catalog.body.contains "\"rmsnorm\"" &&
    !catalog.body.contains "Unpublished") s!"{backend}: the .public view ({catalog.body})"
  -- Authorization and rules before the call: the engine is never reached.
  let before ← engineLog
  let anonymous ← post "/runs" (draftJson "ok") []
  expect (anonymous.status == 401) s!"{backend}: no gateway identity is 401"
  let early ← post "/runs" (draftJson "ok") (signedIn "ada")
  expect (early.status == 422 && early.body == "{\"error\":\"tosRequired\"}") s!"{backend}: before the ToS: tosRequired ({early.body})"
  let uncalibrated ← post "/runs" (draftJson "ok" "GB300") (signedIn "ada")
  expect (uncalibrated.status == 422 && uncalibrated.body.contains "uncalibrated" && uncalibrated.body.contains "GB300")
    s!"{backend}: a payload rule failure, from the snapshot ({uncalibrated.body})"
  let streamedEarly ← postStream svc "/runs" (signedIn "ada" ++ sseAccept) (draftJson "ok")
  expect (streamedEarly.head.status == 422 && streamedEarly.head.header? "content-type" != some "text/event-stream")
    s!"{backend}: a failure before the call is a plain reply even when a stream was asked for"
  expect ((← engineLog).calls == before.calls) s!"{backend}: the engine was not called before authorization and rules"
  let check ← post "/drafts/check" (draftJson "" ) []
  expect (check.status == 422 && check.body == "{\"error\":\"sourceSize\"}") s!"{backend}: CheckDraft (.public) ({check.body})"
  for user in ["ada", "ben"] do
    let accepted ← post "/tos" (.mkObj [("version", .str "2026-11-29")]) (signedIn user)
    expect (accepted.status == 200) s!"{backend}: AcceptTos for {user}"
  -- `.ok`, buffered.
  let rows0 ← runs
  let buffered ← post "/runs" (draftJson "ok") (signedIn "ada")
  expect (buffered.status == 200 && buffered.header? "vary" == some "Accept" &&
    jat (jsonOf buffered) ["ok", "output", "simulatorSha"] == .str "sha-ok" &&
    jat (jsonOf buffered) ["ok", "run"] == toJson (1 : Nat))
    s!"{backend}: .ok, buffered: the receipt ({buffered.status} {buffered.body})"
  expect ((← runs) == rows0 + 1) s!"{backend}: the run was written after the call"
  -- `.ok`, streamed: SSE and NDJSON.
  let sse ← postStream svc "/runs" (signedIn "ada" ++ sseAccept) (draftJson "ok")
  expectStream s!"{backend} SSE" sse "text/event-stream"
  let ndjson ← postStream svc "/runs" (signedIn "ada" ++ ndjsonAccept) (draftJson "ok")
  expectStream s!"{backend} NDJSON" ndjson "application/x-ndjson"
  expect ((← runs) == rows0 + 3) s!"{backend}: each streamed call wrote its run"
  -- `.failed (.compileFailed …)`: the payload survives HTTP, buffered and as a terminal frame.
  let failed ← post "/runs" (draftJson "compile-error") (signedIn "ada")
  expect (failed.status == 422 && jat (jsonOf failed) ["error", "tag"] == .str "compileFailed" &&
    failed.body.contains "unexpected token" && failed.body.contains "\"line\"")
    s!"{backend}: .failed (.compileFailed …) over HTTP ({failed.body})"
  let failedStream ← postStream svc "/runs" (signedIn "ada" ++ sseAccept) (draftJson "compile-error")
  match failedStream.terminal with
  | some frame =>
    expect (stagesOf failedStream == [.str "compiling"] && frame.event == "error" &&
      frame.data.getObjValD "status" == toJson (422 : Nat) && !hasCode frame.data &&
      jat frame.data ["body", "error", "tag"] == .str "compileFailed")
      s!"{backend}: the payload error as the terminal frame ({frame.data.compress})"
  | none => expect false s!"{backend}: the failed stream has no terminal frame"
  let refused ← post "/runs" (draftJson "refused") (signedIn "ada")
  expect (refused.status == 422 && refused.body.contains "policy.gpu") s!"{backend}: .failed (.refused code) ({refused.body})"
  expect ((← runs) == rows0 + 3) s!"{backend}: a failed call rolled back"
  -- `.timedOut` after `timeoutMs` (1500 ms); the engine sees `isCancelled`.
  let cancelledBefore := (← engineLog).cancelled
  let started ← IO.monoMsNow
  let timedOut ← post "/runs" (draftJson "slow") (signedIn "ada")
  let elapsed := (← IO.monoMsNow) - started
  expect (timedOut.status == 422 && timedOut.body == "{\"error\":\"timedOut\"}" && elapsed ≥ 1400 && elapsed < 6000)
    s!"{backend}: .timedOut after the capability's timeout ({timedOut.body}, {elapsed} ms)"
  expect (← eventually 2000 (do return (← engineLog).cancelled == cancelledBefore + 1))
    s!"{backend}: the timed-out engine saw isCancelled"
  -- `.cancelled`: the client disconnects mid-stream.
  let cancelled ← engineLog
  let gone ← postStream svc "/runs" (signedIn "ada" ++ sseAccept) (draftJson "slow") (stopAt := some "event: progress")
  expect (gone.head.status == 200 && stagesOf gone == [.str "queued"]) s!"{backend}: the slow stream started ({gone.raw})"
  expect (← eventually 3000 (do return (← engineLog).cancelled == cancelled.cancelled + 1))
    s!"{backend}: a client disconnect cancels the call (isCancelled)"
  expect (← eventually 2000 (do return (← engineLog).dropped == cancelled.dropped + 1))
    s!"{backend}: after the cancel the engine's progress is dropped"
  IO.sleep 200
  expect ((← runs) == rows0 + 3) s!"{backend}: a cancelled call wrote nothing"
  -- No lock during the call: a concurrent writer commits while it is outstanding, no transaction
  -- is open, and the write samples the clock after the call.
  IO.FS.writeFile clock "1000"
  let concurrent ← IO.mkRef (none : Option Nat)
  let openTransactions ← IO.mkRef (none : Option Nat)
  ExtLabEngine.duringCall.set do
    if let some count := inTransaction then openTransactions.set (some (← count))
    IO.FS.writeFile clock "2000"
    let task ← IO.asTask (LeanApi.Test.postJson svc "/tos" (.mkObj [("version", .str "2026-11-29")]) (signedIn "cleo"))
    if ← eventually 1000 (IO.hasFinished task) then
      if let .ok reply ← IO.wait task then concurrent.set (some reply.status)
  let hooked ← post "/runs" (draftJson "hook") (signedIn "ada")
  ExtLabEngine.duringCall.set (pure ())
  expect (hooked.status == 200) s!"{backend}: the hooked call succeeded ({hooked.body})"
  expect ((← concurrent.get) == some 200) s!"{backend}: a concurrent writer committed during the call ({← concurrent.get})"
  if inTransaction.isSome then
    expect ((← openTransactions.get) == some 0)
      s!"{backend}: no database transaction is open during the call ({← openTransactions.get})"
  let some runId := (jat (jsonOf hooked) ["ok", "run"]).getNat?.toOption
    | expect false s!"{backend}: the hooked receipt has a run"; return
  let saved ← LeanApi.Test.get svc s!"/views/run/{runId}" (signedIn "ada")
  expect (saved.status == 200 && jat (jsonOf saved) ["ok", "value", "createdAt"] == .str "1970-01-01T00:33:20Z" &&
    saved.header? "cache-control" == some "private, no-store")
    s!"{backend}: Clock.now was sampled after the call (2000 s) ({saved.body})"
  let cleo ← post "/runs" (draftJson "ok") (signedIn "cleo")
  expect (cleo.status == 200) s!"{backend}: the concurrent writer's acceptance is visible afterwards"
  -- Owner isolation of the saved run.
  let theirs ← LeanApi.Test.get svc s!"/views/run/{runId}" (signedIn "ben")
  expect (theirs.status == 200 && theirs.body == "{\"ok\":{\"tag\":\"none\"}}") s!"{backend}: another owner's run reads as none"
  expect ((← LeanApi.Test.get svc s!"/views/run/{runId}").status == 401) s!"{backend}: anonymous owner view is 401"
  -- An engine that throws: a framework failure, nothing written.
  let rows1 ← runs
  let crash ← post "/runs" (draftJson "crash") (signedIn "ada")
  expect (crash.status == 500 && crash.header? "x-leanapp-error" == some "external.error" && (← runs) == rows1)
    s!"{backend}: an engine crash is 500 external.error ({crash.status} {crash.headers})"
  let crashStream ← postStream svc "/runs" (signedIn "ada" ++ ndjsonAccept) (draftJson "crash")
  match crashStream.terminal with
  | some frame =>
    expect (frame.event == "error" && frame.data.getObjValD "code" == Json.str "external.error" &&
      frame.data.getObjValD "status" == toJson (500 : Nat))
      s!"{backend}: a framework failure's terminal frame carries its code ({frame.data.compress})"
  | none => expect false s!"{backend}: the crash stream has no terminal frame"
  -- The manifest describes the progress the command streams.
  let manifest ← LeanApi.Test.get svc "/api/manifest"
  expect (manifest.body.contains "\"progress\"" && manifest.body.contains "\"ExtLab.SimStage\"")
    s!"{backend}: the manifest carries SimulateKernel's progress schema"

/-! ### The public and accounts apps (both backends) -/

def publicChecks (backend : String) (svc : Service) : CheckM Unit := do
  let ok ← LeanApi.Test.postJson svc "/runs" (draftJson "ok")
  expect (ok.status == 200 && jat (jsonOf ok) ["ok", "output", "simulatorSha"] == .str "sha-ok")
    s!"{backend} public app: .ok, buffered ({ok.body})"
  let sse ← postStream svc "/runs" sseAccept (draftJson "ok")
  expectStream s!"{backend} public app SSE" sse "text/event-stream"
  let failed ← LeanApi.Test.postJson svc "/runs" (draftJson "compile-error")
  expect (failed.status == 422 && failed.body.contains "compileFailed") s!"{backend} public app: .failed ({failed.body})"
  let short ← LeanApi.Test.postJson svc "/runs" (draftJson "")
  expect (short.status == 422 && short.body == "{\"error\":\"sourceSize\"}") s!"{backend} public app: rule before the call"

def membersChecks (backend : String) (svc : Service) : CheckM Unit := do
  let calls := (← engineLog).calls
  let anonymous ← LeanApi.Test.postJson svc "/runs" (draftJson "ok")
  expect (anonymous.status == 401 && (← engineLog).calls == calls) s!"{backend} accounts app: anonymous is 401, engine not called"
  let joined ← LeanApi.Test.request svc "POST" "/join" [("Accept", "application/vnd.leanapp.token"),
    ("Content-Type", "application/json")] (obj [("email", .str "ada@example.com"), ("password", .str "correct horse battery staple")])
  let some token := strOf (jat (jsonOf joined) ["ok", "token"])
    | expect false s!"{backend} accounts app: join ({joined.status} {joined.body})"; return
  let bearer := [("Authorization", "Bearer " ++ token)]
  let ok ← LeanApi.Test.postJson svc "/runs" (draftJson "ok") bearer
  expect (ok.status == 200 && jat (jsonOf ok) ["ok", "output", "simulatorSha"] == .str "sha-ok")
    s!"{backend} accounts app: .ok for a signed-in member ({ok.body})"
  let ndjson ← postStream svc "/runs" (bearer ++ ndjsonAccept) (draftJson "ok")
  expectStream s!"{backend} accounts app NDJSON" ndjson "application/x-ndjson"
  let failed ← LeanApi.Test.postJson svc "/runs" (draftJson "compile-error") bearer
  expect (failed.status == 422 && failed.body.contains "compileFailed") s!"{backend} accounts app: .failed ({failed.body})"

/-! ### SQLite -/

private def seedSqlite (path : System.FilePath) : IO Unit := do
  let dc ← DbConns.open path (IsSchema.specs ExtLab.server.Database) 1
  try
    let seeded ← DbM.run dc.writer.conn (LeanDb.Native.runCommand (s := ExtLab.server.Database)
      (ExtLab.seedKernels.withResources ExtLab.seedKernels.Requirements.infer))
    unless seeded matches .ok (.ok (.ok 3)) do throw (IO.userError "seed SQLite")
  finally dc.close

def runTable : String := "lapi5_app_user_run"

def sqliteRuns (path : System.FilePath) : IO Nat := do
  let text ← PostAppChecks.sqlite path s!"SELECT count(*) FROM {runTable}"
  return ((text.drop 2).takeWhile Char.isDigit).toString.toNat?.getD 1000000

def liveSqlite : CheckM Unit := do
  let directory : System.FilePath := ".lake/test-db" / s!"external-{← Tokens.generate}"
  IO.FS.createDirAll directory
  let clock := directory / "clock"
  IO.FS.writeFile clock "1000"
  let path := directory / "gateway.sqlite"
  seedSqlite path
  let config : AppConfig := { database := path, clockFile := some clock }
  let ((), results) ← ExtLab.server.withService config gateway fun svc =>
    (gatewayChecks "sqlite" svc clock (sqliteRuns path) none).run {}
  merge results
  let ((), results) ← ExtLabPublic.server.withService { config with database := directory / "public.sqlite" } fun svc =>
    (publicChecks "sqlite" svc).run {}
  merge results
  let ((), results) ← ExtLabMembers.server.withService { config with database := directory / "members.sqlite" }
    fun _ svc => (membersChecks "sqlite" svc).run {}
  merge results
  IO.FS.removeDirAll directory

/-! ### PostgreSQL -/

def gatewayPostgres : PostgresConfig :=
  { tables := ExtLab.server.Database.partitionSchemas, readOnly := ["lapi5_benchmarks"], drainTimeoutMs := 5000 }

def schemas : List String := ["lapi5_app", "lapi5_benchmarks", "lapi5_public", "lapi5_members"]

def dropSchemas (url : String) : IO Unit :=
  admin url (schemas.map fun schema => s!"DROP SCHEMA IF EXISTS \"{schema}\" CASCADE")

private def seedPostgres (url : String) : IO Unit := do
  let conn ← match ← Postgres.Conn.connectUrl url with
    | .ok conn => pure conn
    | .error err => throw (IO.userError s!"seed connection: {err.message}")
  try
    discard <| conn.execUnit "SET search_path TO \"lapi5_benchmarks\""
    let seeded ← Postgres.PgM.run conn (Postgres.runCommand (s := ExtLab.server.Database)
      (ExtLab.seedKernels.withResources ExtLab.seedKernels.Requirements.infer))
    unless seeded matches .ok (.ok 3) do throw (IO.userError "seed the read-only partition")
  finally conn.close

/-- Transactions open on other connections of this database (the checks' own excluded). -/
def openTransactions (url : String) : IO Nat := do
  let text ← scalar url ("SELECT count(*)::text FROM pg_catalog.pg_stat_activity WHERE datname = current_database() " ++
    "AND xact_start IS NOT NULL AND pid <> pg_backend_pid() AND backend_type = 'client backend'")
  return (text.bind String.toNat?).getD 1000000

def livePostgres (url : String) : CheckM Unit := do
  let directory : System.FilePath := ".lake/test-db" / s!"external-pg-{← Tokens.generate}"
  IO.FS.createDirAll directory
  let clock := directory / "clock"
  IO.FS.writeFile clock "1000"
  dropSchemas url
  PostgresServer.verify ExtLab.server.Database url gatewayPostgres
  expect ((← placement url "lapi5_app_user_run") == some "lapi5_app" &&
    (← placement url "lapi5_benchmarks_kernel") == some "lapi5_benchmarks")
    "postgres: the gateway app's partitions in their own schemas"
  seedPostgres url
  let config : AppConfig := { postgresUrl := some url, clockFile := some clock }
  let ((), results) ← ExtLab.server.withPostgres config gateway gatewayPostgres fun svc =>
    (gatewayChecks "postgres" svc clock (PgParityChecks.count url "\"lapi5_app\".\"lapi5_app_user_run\"")
      (some (openTransactions url))).run {}
  merge results
  let ((), results) ← ExtLabPublic.server.withPostgres config { schema := some "lapi5_public", drainTimeoutMs := 5000 }
    fun svc => (publicChecks "postgres" svc).run {}
  merge results
  let ((), results) ← ExtLabMembers.server.withPostgres config { schema := some "lapi5_members", drainTimeoutMs := 5000 }
    fun context svc => do
      expect context.dc.isNone "postgres accounts app: no SQLite handle in its context" |>.run {} |> discard
      (membersChecks "postgres" svc).run {}
  merge results
  expect ((← PgParityChecks.count url "\"lapi5_members\".\"run\"") == 2) "postgres accounts app: the members' runs were written"
  IO.FS.removeDirAll directory

/-! ### The generated client over TCP (`scripts/check_external_fetch.mjs`) -/

/-- `leanapi_native_checks external serve`: the gateway app's executable (SQLite, or PostgreSQL
with `LEANAPP_POSTGRES_URL`; `LEANAPP_EMIT_CLIENT` emits its client instead). -/
def serve : IO UInt32 := ExtLab.server.mainPostgres [] {} gateway gatewayPostgres

def liveFetch (backend : String) (url : Option String) : CheckM Unit := do
  let node ← IO.Process.output { cmd := "node", args := #["--version"] } |>.toBaseIO
  unless node matches .ok { exitCode := 0, .. } do
    IO.println "SKIP: the generated client over TCP (no node)"
    return
  let directory : System.FilePath := ".lake/test-db" / s!"external-fetch-{← Tokens.generate}"
  IO.FS.createDirAll directory
  let exe ← IO.appPath
  let port := if url.isSome then 18289 else 18288
  if let some url := url then dropSchemas url
  let base := #[("LEANAPP_GATEWAY_SECRET", some "lapi5-gateway-secret"), ("LEANDB_PG_URL", none),
    ("LEANAPI_TEST_PG_URL", none), ("LEANAPP_POSTGRES_URL", url),
    ("LEANAPP_DATABASE", some (directory / "fetch.sqlite").toString), ("LEANAPP_PORT", some (toString port))]
  let emitted ← IO.Process.output
    { cmd := exe.toString, args := #["external", "serve"],
      env := base.push ("LEANAPP_EMIT_CLIENT", some (directory / "client").toString) }
  expect (emitted.exitCode == 0) s!"{backend} fetch: the app emitted its client ({emitted.stderr})"
  let child ← IO.Process.spawn
    { cmd := exe.toString, args := #["external", "serve"], env := base, stdout := .null, stderr := .piped }
  let lines ← IO.mkRef (#[] : Array String)
  let reader ← IO.asTask (prio := .dedicated) do
    repeat
      let line ← child.stderr.getLine
      if line.isEmpty then break
      lines.modify (·.push line.trimAscii.toString)
  let ready ← eventually 20000 (do return (← lines.get).any (fun line => (line.splitOn "leanapi.ready").length > 1))
  expect ready s!"{backend} fetch: the executable listens"
  if ready then
    let out ← IO.Process.output
      { cmd := "node", args := #["scripts/check_external_fetch.mjs", s!"http://127.0.0.1:{port}",
          (directory / "client").toString] }
    IO.print out.stdout
    unless out.exitCode == 0 do IO.eprintln out.stderr
    expect (out.exitCode == 0) s!"{backend} fetch: Fetch.mjs drives the served app (exit {out.exitCode})"
  discard <| IO.Process.output { cmd := "kill", args := #["-TERM", toString child.pid] }
  let code ← child.wait
  discard <| IO.wait reader
  expect (code == 0) s!"{backend} fetch: the executable drained and exited 0 (got {code})"
  IO.FS.removeDirAll directory

/-! ### Entry point -/

def run : IO UInt32 := do
  let (_, results) ← (do
    liveSqlite
    liveFetch "sqlite" none
    match ← postgresUrl? with
    | none => IO.println "external: SQLite only (set LEANDB_PG_URL for the PostgreSQL checks)"
    | some url =>
      livePostgres url
      liveFetch "postgres" (some url)
      dropSchemas url
    : CheckM Unit).run {}
  for failure in results.failed do IO.eprintln s!"FAIL: {failure}"
  IO.println s!"External work checks: {results.passed} passed, {results.failed.length} failed"
  return if results.failed.isEmpty then 0 else 1

end ExternalCapChecks
