import LeanApi

/-! The SSE pool (`LeanApi.Http.SsePool`, `docs/runtime_auth_audit.md` RS-7 and RS-8).

* RS-7: a stream is admitted before its response starts; past `maxStreams` (or after `drain`)
  it is refused, and the transport answers `503` with `Retry-After` rather than a `200` whose
  producer never runs.
* RS-8: a producer blocked on external data is woken by its cleanup when the client
  disconnects; the cleanup runs on a thread reserved for it in the SSE pool, exactly once, and
  the stream's slot is released only after both finish. When the producer finishes first, the
  cleanup runs on the producer's own thread.

Every wait is bounded, so a regression fails a check instead of hanging the suite. -/

namespace Tests.SseStream

open LeanApi LeanApi.Test LeanApi.Http Std Std.Http Std.Async

/-- Poll `p` every 5 ms for up to `ms`; its last value. -/
private def waitFor (ms : Nat) (p : IO Bool) : IO Bool := do
  for _ in [0:ms / 5] do
    if ← p then return true
    IO.sleep 5
  p

private def resolved (promise : IO.Promise α) : IO Bool := IO.hasFinished promise.result?

/-- A producer blocked until its cleanup wakes it (an invalidation feed's `recv`, say). -/
structure Blocked where
  entered : IO.Promise Unit
  woke : IO.Promise Unit
  finished : IO.Promise Unit
  cleanups : IO.Ref Nat
  producerThread : IO.Ref UInt64
  cleanupThread : IO.Ref UInt64

private def Blocked.new : IO Blocked := do
  return { entered := ← IO.Promise.new, woke := ← IO.Promise.new, finished := ← IO.Promise.new
           cleanups := ← IO.mkRef 0, producerThread := ← IO.mkRef 0, cleanupThread := ← IO.mkRef 0 }

private def Blocked.stream (b : Blocked) (fail : Bool := false) : SseStream := fun writer => do
  try
    writer.withCleanup
      (do
        b.producerThread.set (← IO.getTID)
        b.entered.resolve ()
        discard <| IO.wait b.woke.result?
        if fail then throw (IO.userError "producer failure"))
      (do
        b.cleanupThread.set (← IO.getTID)
        b.cleanups.modify (· + 1)
        b.woke.resolve ())
  finally b.finished.resolve ()

private def isOk : Except SubmitError α → Bool | .ok _ => true | .error _ => false
private def refusal : Except SubmitError α → Option SubmitError | .error e => some e | .ok _ => none

def run : TestM Unit := do
  section_ "SSE pool (RS-7): bounded admission, 503 before the stream starts" do
    let pool ← SsePool.new (maxStreams := 1) (keepAliveMs := 60000)
    checkEq "one stream, two threads (producer + cleanup)" ((← pool.stats).maxThreads, pool.maxStreams) (2, 1)
    let first ← Blocked.new
    let started ← Async.block (SseStream.start first.stream none 60000 pool)
    check "first stream admitted" (isOk started)
    check "its producer runs" (← waitFor 2000 (resolved first.entered))
    checkEq "one stream active" (← pool.active) 1
    -- A second stream is refused before anything starts: no producer, no slot taken.
    let second ← Blocked.new
    let refused ← Async.block (SseStream.start second.stream none 60000 pool)
    check "second stream refused as busy" (refusal refused == some .busy)
    check "refused producer never ran" !(← resolved second.entered)
    checkEq "still one stream active" (← pool.active) 1
    -- At the transport edge the refusal is a 503 with Retry-After, not a 200 with heartbeats.
    let response ← Async.block ((Res.sse second.stream).toStd none 60000 pool)
    checkEq "transport answers 503" response.line.status.toCode 503
    let reply := sseRefused .busy
    check "503 problem with Retry-After and no-store"
      (reply.status == 503 && reply.header? "retry-after" == some "1" &&
        reply.header? "cache-control" == some "no-store" &&
        reply.header? "content-type" == some "application/problem+json")
    -- The legacy `toStd` (a caller already committed to 200) ends at once instead of hanging.
    let legacy ← Async.block (SseStream.toStd second.stream none 60000 pool)
    check "legacy refused body is closed" (← Async.block legacy.isClosed)
    -- RS-8: the client disconnects; the blocked producer is woken by its cleanup.
    let .ok body := started | throw (IO.userError "first stream body")
    Async.block body.close
    check "cleanup woke the blocked producer" (← waitFor 2000 (resolved first.finished))
    checkEq "cleanup ran exactly once" (← first.cleanups.get) 1
    check "cleanup ran on its own pool thread, not the producer's"
      ((← first.cleanupThread.get) != (← first.producerThread.get) && (← first.cleanupThread.get) != 0)
    check "slot released after producer and cleanup" (← waitFor 2000 (return (← pool.active) == 0))
    check "pool started a thread for the producer and one for the cleanup" ((← pool.stats).started ≥ 2)
    -- The slot is reusable.
    let third ← Blocked.new
    let again ← Async.block (SseStream.start third.stream none 60000 pool)
    check "a new stream is admitted after release" (isOk again)
    check "its producer runs" (← waitFor 2000 (resolved third.entered))
    let .ok body := again | throw (IO.userError "third stream body")
    Async.block body.close
    check "third stream ends on close" (← waitFor 2000 (resolved third.finished))
    check "third slot released" (← waitFor 2000 (return (← pool.active) == 0))
    discard <| pool.drain 2000

  section_ "SSE pool (RS-8): producer finishes first, failures still release" do
    let pool ← SsePool.new (maxStreams := 2) (keepAliveMs := 60000)
    -- The producer returns on its own: the cleanup runs once, on the producer's thread.
    let cleanups ← IO.mkRef 0
    let threads ← IO.mkRef ((0 : UInt64), (0 : UInt64))
    let done ← IO.Promise.new (α := Unit)
    let quick : SseStream := fun writer => do
      writer.withCleanup
        (do
          let tid ← IO.getTID
          threads.modify fun (_, c) => (tid, c))
        (do
          let tid ← IO.getTID
          threads.modify fun (p, _) => (p, tid)
          cleanups.modify (· + 1))
      done.resolve ()
    let started ← Async.block (SseStream.start quick none 60000 pool)
    check "quick stream admitted" (isOk started)
    check "quick producer returns" (← waitFor 2000 (resolved done))
    checkEq "cleanup ran exactly once" (← cleanups.get) 1
    let (producer, cleanup) ← threads.get
    check "cleanup ran on the producer's own thread" (producer == cleanup && producer != 0)
    check "quick slot released" (← waitFor 2000 (return (← pool.active) == 0))
    -- A producer that throws after being woken still releases its slot.
    let failing ← Blocked.new
    let started ← Async.block (SseStream.start (failing.stream (fail := true)) none 60000 pool)
    check "failing stream admitted" (isOk started)
    check "failing producer runs" (← waitFor 2000 (resolved failing.entered))
    let .ok body := started | throw (IO.userError "failing stream body")
    Async.block body.close
    check "failing producer finished" (← waitFor 2000 (resolved failing.finished))
    checkEq "its cleanup ran once" (← failing.cleanups.get) 1
    check "failing slot released" (← waitFor 2000 (return (← pool.active) == 0))
    -- Drain stops admission: a new stream is refused as stopped (503 "shutting down").
    check "drain completes" (← pool.drain 2000)
    let late ← Async.block (SseStream.start quick none 60000 pool)
    check "after drain a stream is refused as stopped" (refusal late == some .stopped)
    checkEq "stopped refusal is 503" (sseRefused .stopped).status 503

end Tests.SseStream
