import Lean.Data.Json
import LeanApi.Runtime.Blocking
import Std.Http
import Std.Sync.Semaphore

namespace LeanApi.Http

/-- A single SSE event. Data may contain multiple lines. -/
inductive SseEvent where
  | message (event data : String)
  | comment (text : String)
  /-- Bytes written as they are: the frames of a stream in another framing (one NDJSON line,
  or the empty line an NDJSON stream sends as its heartbeat). -/
  | raw (text : String)

private def lines (text : String) : List String :=
  ((text.replace "\r\n" "\n").replace "\r" "\n").splitOn "\n"

def SseEvent.render : SseEvent → String
  | .message event data =>
    let name := if event.contains '\r' || event.contains '\n' then "" else s!"event: {event}\n"
    name ++ String.join ((lines data).map (s!"data: {·}\n")) ++ "\n"
  | .comment text => String.join ((lines text).map (s!": {·}\n")) ++ "\n"
  | .raw text => text

/-- The heartbeat of an SSE stream: a comment, which clients ignore. -/
def SseEvent.keepalive : SseEvent := .comment "keepalive"

def SseEvent.json (event : String) (value : Lean.Json) : SseEvent :=
  .message event value.compress

/-! ## The SSE pool (RS-7, RS-8)

A stream's producer is a long-lived blocking job: it waits on external data (an invalidation
feed, a command's preparation) for as long as the client stays connected. Producers therefore
run on their own bounded pool, never on the request pool (`blockingThreads`), whose threads
are the HTTP edge's admission budget:

* **Admission (RS-7).** At most `maxStreams` streams produce at once. A stream is admitted
  before its response starts; past the bound (or after `shutdown`) it is refused, and the
  transport answers `503` with `Retry-After` (`Res.toStd`) instead of a `200` whose producer
  never runs.
* **Cleanup (RS-8).** A producer blocked on external data is woken by its cleanup when the
  client disconnects, so the cleanup must run while the producer still holds its thread. The
  pool has two threads per stream, one for the producer and one for its cleanup, so an
  admitted stream's cleanup always finds a thread: it never queues behind the producers it has
  to wake. When the producer finishes first, the cleanup runs on the producer's own thread.
  Either way it runs exactly once, and the stream's slot is released only after the producer
  and its cleanup are done. -/

/-- The bounded pool of SSE producers. See the section comment. -/
structure SsePool where
  private threads : LeanApi.Threads
  private streams : Std.Mutex Nat
  /-- Streams producing at once; past it a new stream is refused (503). -/
  maxStreams : Nat
  deriving Nonempty

namespace SsePool

/-- A pool for `maxStreams` concurrent streams (at least 1): `2 * maxStreams` threads, so each
admitted stream has a thread for its producer and one for its cleanup. -/
def new (maxStreams : Nat := 64) (keepAliveMs : Nat := 1000) : BaseIO SsePool := do
  let maxStreams := max 1 maxStreams
  return { threads := ← LeanApi.Threads.new keepAliveMs (2 * maxStreams) maxStreams
           streams := ← Std.Mutex.new 0
           maxStreams }

/-- Streams currently admitted (producing, or finishing their cleanup). -/
def active (pool : SsePool) : BaseIO Nat := pool.streams.atomically get

/-- The pool's thread counters. -/
def stats (pool : SsePool) : BaseIO LeanApi.Threads.Stats := pool.threads.stats

private def admit (pool : SsePool) : BaseIO (Except LeanApi.SubmitError Unit) := do
  if ← pool.threads.isStopped then return .error .stopped
  pool.streams.atomically do
    let count ← get
    if count < pool.maxStreams then
      set (count + 1)
      return .ok ()
    else return .error .busy

private def release (pool : SsePool) : BaseIO Unit :=
  pool.streams.atomically (modify (· - 1))

/-- Run a stream's cleanup on one of the pool's threads. An admitted stream always has one
(see the section comment); should the pool still refuse (a thread exiting at that instant),
the cleanup gets a thread of its own: at most one per admitted stream, so still bounded. -/
private def spawnCleanup (pool : SsePool) (cleanup : IO Unit) : BaseIO (Task (Except IO.Error Unit)) := do
  match ← pool.threads.trySpawn cleanup with
  | .ok task => return task
  | .error _ => IO.asTask cleanup .dedicated

/-- Wait (at most `timeoutMs`) for the running streams to finish, then end the idle threads.
True when every stream finished in time. With `stopAdmitting` (the default) new streams are
refused from then on (`.stopped`); without it, as `serve` drains the process-wide request
pool, the pool keeps admitting, so a process may serve again. -/
def drain (pool : SsePool) (timeoutMs : Nat := 10000) (stopAdmitting : Bool := true) : BaseIO Bool :=
  pool.threads.drain timeoutMs stopAdmitting

end SsePool

/-- The process-wide SSE pool behind `Res.sse` streams. Its bound is read once at startup from
`LEANAPI_MAX_SSE_STREAMS` (default 64 streams, so 128 threads). -/
initialize sseStreams : SsePool ← do
  let bound := ((← IO.getEnv "LEANAPI_MAX_SSE_STREAMS").bind String.toNat?).getD 64
  SsePool.new bound

/-- The producer cooperatively stops when `send` returns false or `isClosed` becomes true.
`withCleanup` also unblocks producers waiting for external data on disconnect. -/
structure SseWriter where
  send : SseEvent → IO Bool
  private closed : Std.CancellationContext
  private pool : SsePool

def SseWriter.isClosed (writer : SseWriter) : BaseIO Bool := writer.closed.isCancelled

open Std Std.Http Std.Async in
/-- Run `cleanup` exactly once: when the transport closes while `produce` runs (on a thread
reserved for it in the SSE pool, so it can wake a producer blocked on external data), or
otherwise when `produce` returns (on the producer's own thread). Returns after both are done.
Cleanup must be safe concurrently with the producer and must wake a blocked receive. A
failing cleanup does not mask the producer's own outcome. -/
def SseWriter.withCleanup (writer : SseWriter) (produce cleanup : IO Unit) : IO Unit := do
  let ran ← IO.mkRef false
  let once : IO Unit := do
    unless ← ran.modifyGet (fun done => (done, true)) do
      try cleanup catch _ => pure ()
  let finished ← CancellationContext.new
  let pool := writer.pool
  let watcher ← Async.block <| Async.async do
    let closedFirst ← Selectable.one #[
      .case writer.closed.doneSelector (fun _ => pure true),
      .case finished.doneSelector (fun _ => pure false)]
    if closedFirst then
      discard <| await (← pool.spawnCleanup once)
  try produce finally
    finished.cancel .cancel
    try AsyncTask.block watcher catch _ => pure ()
    once

abbrev SseStream := SseWriter → IO Unit

open Std Std.Http Std.Async in
/-- Start a producer on `pool`, off the HTTP scheduler. `.error` when the pool refuses the
stream (`.busy` past `maxStreams`, `.stopped` after `drain`): nothing was started, and the
caller answers before any response byte is sent. The rendezvous body bounds queued writes;
closing it releases any blocked send. The heartbeat (`heartbeat`, an SSE comment by default)
shares the send permit with events. -/
def SseStream.start (produce : SseStream) (parent : Option Std.CancellationContext)
    (heartbeatMs : Nat := 15000) (pool : SsePool := sseStreams)
    (heartbeat : SseEvent := .keepalive) :
    Async (Except LeanApi.SubmitError Body.Any) := do
  if let .error refused ← pool.admit then return .error refused
  let body ← Body.mkStream
  let closed ← match parent with | some ctx => ctx.fork | none => CancellationContext.new
  let permit ← Semaphore.new 1
  let close := do
    closed.cancel .cancel
    body.close
  let send (event : SseEvent) : Async Bool := do
    if ← closed.isCancelled then return false
    try
      body.send (.ofByteArray event.render.toUTF8)
      return !(← closed.isCancelled)
    catch _ =>
      closed.cancel .cancel
      return false
  let job : IO Unit := do
    try
      unless ← closed.isCancelled do
        produce {
          closed
          pool
          send := fun event => Async.block do
            await (← permit.acquire)
            try send event finally permit.release }
    catch _ => pure ()
    finally
      try Async.block close catch _ => pure ()
      pool.release
  match ← pool.threads.trySpawn job with
  | .error refused =>
    pool.release
    close
    return .error refused
  | .ok _ =>
    Async.background do
      Selectable.one #[.case closed.doneSelector pure]
      body.close
    Async.background do
      repeat
        let tick ← Selector.sleep (Std.Time.Millisecond.Offset.ofNat heartbeatMs)
        let alive ← Selectable.one #[.case closed.doneSelector (fun _ => pure false),
          .case tick (fun _ => pure true)]
        unless alive do break
        if ← permit.tryAcquire then
          try
            unless ← send heartbeat do break
          finally permit.release
    return .ok { Body.Any.ofBody body with close }

open Std Std.Http Std.Async in
/-- `start`, for callers that have already committed to a `200`: a refused stream is a body
that ends at once (an `EventSource` client reconnects), never one that hangs with
heartbeats only. `Res.toStd` uses `start` and answers a refusal with `503`. -/
def SseStream.toStd (produce : SseStream) (parent : Option Std.CancellationContext)
    (heartbeatMs : Nat := 15000) (pool : SsePool := sseStreams)
    (heartbeat : SseEvent := .keepalive) : Async Body.Any := do
  match ← produce.start parent heartbeatMs pool heartbeat with
  | .ok body => return body
  | .error _ =>
    let body ← Body.mkStream
    body.close
    return Body.Any.ofBody body

end LeanApi.Http
