/-
  The transport edge. The only module that touches `Std.Http` request and
  response types (risk mitigation: `Std.Http` may change between
  toolchains; it is kept behind this one module).

  Per request:
  1. Decode the head into a `Req` (method, decoded path, query, headers,
     peer address). Unsupported methods: 501. Undecodable paths: 400.
  2. Ask the router for the route's body limit and read the body while
     streaming, stopping with 413 as soon as the limit is exceeded
     (a `Content-Length` over the limit is refused before reading, and an
     empty body is not read).
  3. Run the app on a blocking thread, reused between requests (handlers
     do blocking `IO`: SQLite, FFI), so async pool threads are never
     pinned. Admission is bounded (`Threads.tryAdmit`): when the pool has
     no free thread, or `maxInFlightRequests` requests already run, the
     answer is 503 with `Retry-After: 1`, checked before the body is read
     and again when the app is started.
  4. Encode the `Res`.

  Transport limits (header count and bytes, URI and request-line length,
  header and body timeouts, a transport body cap) are `Std.Http.Config`
  settings, set explicitly in `defaultHttpConfig`.
-/
import Std.Http
import LeanApi.Http.Middleware

namespace LeanApi

open Std Std.Http Std.Async

/-- An application ready to serve: the app (router wrapped in middleware)
    plus the router, for per-route body limits. -/
structure Service where
  app : App
  /-- `some n`: read at most `n` bytes. `none`: do not read the body. -/
  bodyLimit : Req → Option Nat := fun _ => some (1024 * 1024)
  /-- Protocol adapters may preserve their envelope at the buffering boundary. -/
  bodyTooLarge : Req → Nat → Res := fun _ limit =>
    (Problem.make 413 (some s!"body exceeds {limit} bytes")).toRes
  errorResponse : Req → Res := fun _ => (Problem.make 500).toRes
  /-- Native credential/domain adapters can suppress private exception text. -/
  logErrors : Bool := true

def Service.ofRouter (r : Router) (stack : Stack := {}) : Service :=
  { app := stack.apply r.app, bodyLimit := r.bodyLimit }

/-- Decode a request head. `none` when the method is not routable. -/
def decodeHead (line : Request.Head) (remote : Option String) : Except Res Req := do
  let some m := Method.ofStd? line.method
    | throw (Problem.make 501 (some s!"method {line.method} is not supported")).toRes
  let pathObj := line.uri.path
  let rawSegs := pathObj.segments.toList.map toString
  let trailing := rawSegs.length > 1 && rawSegs.getLast? == some ""
  let rawSegs := if rawSegs == [""] then [] else if trailing then rawSegs.dropLast else rawSegs
  let some segs := rawSegs.mapM (fun s => Url.percentDecode s)
    | throw (Problem.badRequest "path is not valid percent-encoded UTF-8").toRes
  if segs.any (·.isEmpty) then
    throw (Problem.badRequest "empty path segment").toRes
  let query := line.uri.query.toArray.toList.map fun (k, v) => do
    let k ← Url.percentDecode (toString k) true
    let v ← match v with
      | some e => Url.percentDecode (toString e) true
      | none => some ""
    return (k, v)
  let headers := line.headers.toList.map fun (k, v) => (k.value, v.value)
  return { method := m, path := segs, target := toString line.uri, trailingSlash := trailing,
           query := query.filterMap id, queryMalformed := query.any Option.isNone,
           headers, remoteAddr := remote }

/-- Read at most `limit` bytes; `none` as soon as the body is longer. The
    check runs before a chunk is kept, so at most `limit` bytes are held, with
    or without `Content-Length` (chunked bodies too). Chunks are kept and copied
    once at the end, so reading is linear in the body size. -/
partial def readLimited (stream : Body.Stream) (limit : Nat) : ContextAsync (Option ByteArray) := do
  let rec loop (chunks : Array ByteArray) (size : Nat) : ContextAsync (Option ByteArray) := do
    match ← Body.Stream.NextChunk.nextChunk stream with
    | none => return some (chunks.foldl (· ++ ·) (ByteArray.emptyWithCapacity size))
    | some chunk =>
      let size := size + chunk.data.size
      if size > limit then return none
      loop (chunks.push chunk.data) size
  loop #[] 0

/-- Run blocking work on a reused blocking thread and await it without
    occupying an async pool thread. Not admission-controlled (it uses
    `spawnBlocking`); the HTTP edge uses `runAdmitted`. -/
def runBlocking (act : IO α) : Async α := do
  match ← await (← spawnBlocking act) with
  | .ok a => pure a
  | .error e => throw e

/-- Run `act` through edge admission on `threads` (`Threads.tryAdmit`) and
    await it without occupying an async pool thread. `.error` when it was
    not admitted; an exception from `act` is rethrown. -/
def runAdmitted (threads : Threads) (limit : Nat) (act : IO α) : Async (Except SubmitError α) := do
  match ← threads.tryAdmit limit act with
  | .error e => return .error e
  | .ok task =>
    match ← await task with
    | .ok a => return .ok a
    | .error e => throw e

/-- 503 for a request the blocking pool could not take. -/
def busyResponse (e : SubmitError) : Res :=
  let detail := match e with
    | .busy => "server is at capacity; retry shortly"
    | .stopped => "server is shutting down"
  ((Problem.make 503 (some detail)).withHeader "retry-after" "1").toRes

/-- The `Std.Http` handler for a service, admitting requests to `threads`
    with at most `maxInFlight` in flight (default `threads.edgeLimit`: three
    quarters of the pool). Refused requests get `busyResponse` (503). -/
def Service.handlerOn (svc : Service) (threads : Threads) (maxInFlight : Option Nat := none)
    (log : String → IO Unit := IO.eprintln) :
    Request Body.Stream → ContextAsync (Response Body.Any) := fun request => do
  let limit := threads.edgeLimit maxInFlight
  let remote := (request.extensions.get Server.RemoteAddr).map (toString ·.addr)
  let res ← match decodeHead request.line remote with
    | .error r => pure r
    | .ok req =>
      match svc.bodyLimit req with
      | none =>
        try
          match ← runAdmitted threads limit (svc.app req) with
          | .ok res => pure res
          | .error e => pure (busyResponse e)
        catch _ => pure (svc.errorResponse req)
      | some limit' =>
      -- Refuse before reading a body that could not be served anyway.
      match ← threads.admissible limit with
      | .error e => pure (busyResponse e)
      | .ok () =>
      -- Awaiting even an empty stream costs a trip through the async
      -- scheduler, so a body declared empty (a GET, say) is not read.
      let body? ← match ← request.body.getKnownSize with
        | some (.fixed 0) => pure (some ByteArray.empty)
        | some (.fixed n) => if n > limit' then pure none else readLimited request.body limit'
        | _ => readLimited request.body limit'
      match body? with
      | none => pure (svc.bodyTooLarge req limit')
      | some body =>
        try
          match ← runAdmitted threads limit (svc.app { req with body }) with
          | .ok res => pure res
          | .error e => pure (busyResponse e)
        catch e => do
          if svc.logErrors then
            log s!"\{\"event\":\"error\",\"error\":{Lean.Json.str (toString e) |>.compress}}"
          pure (svc.errorResponse req)
  let res := if request.line.method == .head then { res with stream := none } else res
  res.toStd (some (← ContextAsync.getContext))

/-- The `Std.Http` handler for a service on the process-wide pool
    (`blockingThreads`) with the default admission limit. -/
def Service.handler (svc : Service) (log : String → IO Unit := IO.eprintln) :
    Request Body.Stream → ContextAsync (Response Body.Any) :=
  svc.handlerOn blockingThreads none log

/-- Transport limits, explicit rather than inherited:

    * `maxHeaders` 50 and `maxHeaderBytes` 32 KiB (all header lines; over
      either: 431), `maxHeaderNameLength` 256, `maxHeaderValueLength` 8 KiB
      (a JWT bearer token or cookie must fit), `maxUriLength` and
      `maxStartLineLength` 8 KiB, at most 8 leading empty lines.
    * `headerTimeout` 5 s to receive a whole head once its first byte arrives
      (slow-header clients, "Slowloris"); `lingeringTimeout` 20 s for each
      read while a request is in progress (a slow body), and above the 15 s
      SSE heartbeat; `keepAliveTimeout` 12 s between requests;
      `maxRequests` 100 per connection; `maxConnections` 1024.
    * `maxBodySize` 64 MiB and `maxChunkSize` 8 MiB: a backstop for the
      whole transport. The effective limit is each route's `bodyLimit`
      (1 MiB by default), enforced by `readLimited`.

    No total-request deadline exists in `Std.Http`: a client that sends one
    byte per `lingeringTimeout` keeps a connection; `maxConnections` bounds
    how many such clients a server holds. -/
def defaultHttpConfig : Std.Http.Config :=
  { generateDate := true
    maxConnections := 1024
    maxRequests := 100
    maxHeaders := 50
    maxHeaderBytes := 32 * 1024
    maxHeaderNameLength := 256
    maxHeaderValueLength := 8 * 1024
    maxUriLength := 8 * 1024
    maxStartLineLength := 8 * 1024
    maxLeadingEmptyLines := 8
    headerTimeout := 5000
    lingeringTimeout := 20000
    keepAliveTimeout := ⟨12000, by decide⟩
    maxBodySize := 64 * 1024 * 1024
    maxChunkSize := 8 * 1024 * 1024
    maxTrailerHeaders := 20 }

structure ServeConfig where
  host : String := "127.0.0.1"
  port : UInt16 := 8080
  /-- Transport settings (`defaultHttpConfig`). `maxConnections` (default 1024) caps open
      connections; past it, new ones wait in the listen backlog. For long-lived SSE,
      the lingering timeout must exceed the 15-second heartbeat. -/
  http : Std.Http.Config := defaultHttpConfig
  /-- Connections the kernel queues before `accept`. The OS may cap it:
      macOS at `kern.ipc.somaxconn` (128 by default), where a burst beyond
      `maxConnections` plus the backlog fails to connect. -/
  backlog : UInt32 := 1024
  /-- Stop accepting and drain on SIGTERM / SIGINT. -/
  handleSignals : Bool := true
  log : String → IO Unit := IO.eprintln
  /-- Requests whose app runs at once on the blocking pool; past it, 503.
      `none`: three quarters of the pool (96 of the default 128 threads),
      leaving the rest for work that requests start (`timeout`, SSE). The
      pool's own size is process-wide: see `blockingThreads`. -/
  maxInFlightRequests : Option Nat := none
  /-- After the transport has shut down, wait at most this long for blocking
      jobs still running (a `timeout`ed app, SSE cleanup). -/
  drainTimeoutMs : Nat := 10000

/-- Serve until SIGTERM/SIGINT, then shut down gracefully: stop accepting,
    let active connections finish, drain the blocking pool (at most
    `drainTimeoutMs`), end its idle threads, return. `onReady` receives the
    bound port. -/
def serve (svc : Service) (cfg : ServeConfig := {}) (onReady : UInt16 → IO Unit := fun _ => pure ())
    (draining : Option (IO.Ref Bool) := none) : IO Unit := do
  let some ip := Net.IPv4Addr.ofString cfg.host
    | throw (IO.userError s!"invalid IPv4 host {cfg.host}")
  let addr : Net.SocketAddress := .v4 { addr := ip, port := cfg.port }
  let handler := Std.Http.Server.Handler.ofFn (svc.handlerOn blockingThreads cfg.maxInFlightRequests cfg.log)
  let server ← Async.block (Std.Http.Server.serve addr handler cfg.http cfg.backlog)
  onReady cfg.port
  cfg.log (Lean.Json.mkObj [("event", .str "leanapi.ready"), ("host", .str cfg.host),
    ("port", Lean.Json.num cfg.port.toNat),
    ("maxBlockingThreads", Lean.Json.num blockingThreads.maxThreads),
    ("maxInFlightRequests", Lean.Json.num (blockingThreads.edgeLimit cfg.maxInFlightRequests))]).compress
  if cfg.handleSignals then
    let term ← Signal.Waiter.mk .sigterm false
    let int ← Signal.Waiter.mk .sigint false
    let tt ← term.wait
    let ti ← int.wait
    let _ ← IO.waitAny [tt.map (fun _ => ()), ti.map (fun _ => ())]
    if let some d := draining then d.set true
    cfg.log "{\"event\":\"leanapi.draining\"}"
    Async.block server.shutdownAndWait
    cfg.log "{\"event\":\"leanapi.stopped\"}"
  else
    Async.block server.waitShutdown
  -- Jobs that outlive their connection (an app past its `timeout`, SSE
  -- cleanup) finish here; the pool keeps admitting so their nested work is
  -- not refused. Idle blocking threads would hold up the program's exit.
  let drained ← blockingThreads.drain cfg.drainTimeoutMs (stopAdmitting := false)
  let st ← blockingThreads.stats
  cfg.log (Lean.Json.mkObj [("event", .str "leanapi.drained"), ("complete", .bool drained),
    ("active", Lean.Json.num st.active), ("queued", Lean.Json.num st.queued)]).compress

end LeanApi
