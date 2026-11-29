import Lean.Data.Json
import LeanApi.Runtime.Blocking
import Std.Http
import Std.Sync.Semaphore

namespace LeanApi.Http

/-- A single SSE event. Data may contain multiple lines. -/
inductive SseEvent where
  | message (event data : String)
  | comment (text : String)

private def lines (text : String) : List String :=
  ((text.replace "\r\n" "\n").replace "\r" "\n").splitOn "\n"

def SseEvent.render : SseEvent → String
  | .message event data =>
    let name := if event.contains '\r' || event.contains '\n' then "" else s!"event: {event}\n"
    name ++ String.join ((lines data).map (s!"data: {·}\n")) ++ "\n"
  | .comment text => String.join ((lines text).map (s!": {·}\n")) ++ "\n"

def SseEvent.json (event : String) (value : Lean.Json) : SseEvent :=
  .message event value.compress

/-- The producer cooperatively stops when `send` returns false or `isClosed` becomes true.
`withCleanup` also unblocks producers waiting for external data on disconnect. -/
structure SseWriter where
  send : SseEvent → IO Bool
  private closed : Std.CancellationContext

def SseWriter.isClosed (writer : SseWriter) : BaseIO Bool := writer.closed.isCancelled

open Std Std.Http Std.Async in
/-- Run cleanup once, on either transport close or completion of the producer.
Cleanup must be safe concurrently with the producer and must wake a blocked receive. -/
def SseWriter.withCleanup (writer : SseWriter) (produce cleanup : IO Unit) : IO Unit := do
  let finished ← CancellationContext.new
  let task ← Async.block <| Async.async do
    Selectable.one #[
      .case writer.closed.doneSelector pure,
      .case finished.doneSelector pure]
    await (← spawnBlocking cleanup) >>= Async.ofExcept
  try produce finally
    finished.cancel .cancel
    AsyncTask.block task

abbrev SseStream := SseWriter → IO Unit

open Std Std.Http Std.Async in
/-- Serve a producer off the HTTP scheduler. The rendezvous body bounds queued writes;
closing it releases any blocked send. The heartbeat shares the send permit with events. -/
def SseStream.toStd (produce : SseStream) (parent : Option Std.CancellationContext)
    (heartbeatMs : Nat := 15000) : Async Body.Any := do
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
          unless ← send (.comment "keepalive") do break
        finally permit.release
  discard <| spawnBlocking do
    try
      unless ← closed.isCancelled do
        produce {
          closed
          send := fun event => Async.block do
            await (← permit.acquire)
            try send event finally permit.release }
    catch _ => pure ()
    finally Async.block close
  return { Body.Any.ofBody body with close }

end LeanApi.Http
