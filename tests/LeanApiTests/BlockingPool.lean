import LeanApi

/-! The bounded blocking pool (`Threads`) and the HTTP edge's admission (THE-284).
Every wait is bounded, so a regression fails a check instead of hanging the suite. -/

namespace Tests.BlockingPool

open LeanApi LeanApi.Test

/-- Poll `p` every 5 ms for up to `ms`; its last value. -/
def waitFor (ms : Nat) (p : IO Bool) : IO Bool := do
  for _ in [0:ms / 5] do
    if ← p then return true
    IO.sleep 5
  p

/-- The task's value if it finishes within `ms`. -/
def waitBounded (t : Task α) (ms : Nat) : IO (Option α) := do
  if ← waitFor ms (IO.hasFinished t) then return some (← IO.wait t) else return none

def isBusy : Except SubmitError α → Bool | .error .busy => true | _ => false
def isStopped : Except SubmitError α → Bool | .error .stopped => true | _ => false

def errText : Except IO.Error α → String | .error e => toString e | .ok _ => ""

/-- Sample `liveCount` every millisecond until `stop`; the maximum seen. -/
def sampleLive (t : Threads) (stop : IO.Ref Bool) : IO (Task (Except IO.Error Nat)) :=
  IO.asTask (prio := .dedicated) do
    let mut most := 0
    while !(← stop.get) do
      most := max most (← t.liveCount)
      IO.sleep 1
    return max most (← t.liveCount)

def run : TestM Unit := do
  section_ "bounded pool: saturation under concurrent trySpawn" do
    let t ← Threads.new (keepAliveMs := 60000) (maxThreads := 8) (maxQueued := 16)
    checkEq "bounds recorded" (t.maxThreads, t.maxQueued) (8, 16)
    let gate ← IO.Promise.new (α := Unit)
    let stop ← IO.mkRef false
    let sampler ← sampleLive t stop
    -- 200 submissions from 10 submitters at once.
    let submitters ← (List.range 10).mapM fun k => IO.asTask (prio := .dedicated) do
      let mut out := #[]
      for i in [0:20] do
        let v := k * 20 + i
        out := out.push (v, ← t.trySpawn (do IO.wait gate.result!; pure v))
      return out
    let mut all := #[]
    for s in submitters do
      match ← IO.wait s with
      | .ok xs => all := all ++ xs
      | .error e => throw e
    let admitted := all.filterMap fun (v, r) => r.toOption.map (v, ·)
    checkEq "200 submissions" all.size 200
    checkEq "admitted = maxThreads + maxQueued" admitted.size 24
    checkEq "the rest are busy" (all.filter (isBusy ·.2)).size 176
    checkEq "exactly 8 active" (← t.activeCount) 8
    checkEq "exactly 16 queued" (← t.queuedCount) 16
    checkEq "8 live" (← t.liveCount) 8
    checkEq "none idle" (← t.idleCount) 0
    checkEq "rejections counted" (← t.stats).rejected 176
    gate.resolve ()
    let mut correct := 0
    for (v, task) in admitted do
      if let some (.ok r) ← waitBounded task 5000 then
        if r == v then correct := correct + 1
    checkEq "every admitted job returns its own value" correct 24
    check "metrics return to 0 active / 0 queued"
      (← waitFor 2000 do return (← t.activeCount) == 0 && (← t.queuedCount) == 0)
    checkEq "threads went idle, none exited" (← t.idleCount) 8
    stop.set true
    let most ← IO.ofExcept (← IO.wait sampler)
    check "live never above maxThreads" (most ≤ 8) s!"saw {most}"
    checkEq "threads started" (← t.stats).started 8
    -- after the burst, the pool admits again and reuses an idle thread
    let r ← t.trySpawn (pure 7 : IO Nat)
    match r with
    | .ok task => checkEq "admits after the burst" ((← waitBounded task 2000).bind (·.toOption)) (some 7)
    | .error e => check "admits after the burst" false (toString e)
    checkEq "no thread started for it" (← t.stats).started 8
    t.shutdown
    check "trySpawn after shutdown is stopped" (isStopped (← t.trySpawn (pure () : IO Unit)))
    check "tryAdmit after shutdown is stopped" (isStopped (← t.tryAdmit 100 (pure () : IO Unit)))
    let late ← t.spawn (pure () : IO Unit)
    checkEq "spawn after shutdown resolves to an error" (errText (← IO.wait late)) "blocking pool stopped"
    check "every thread exits after shutdown" (← t.awaitTermination 2000)
    checkEq "live 0" (← t.liveCount) 0

  section_ "bounded pool: legacy spawn when saturated" do
    let t ← Threads.new (keepAliveMs := 60000) (maxThreads := 2) (maxQueued := 2)
    let gate ← IO.Promise.new (α := Unit)
    let held ← (List.range 4).mapM fun i => t.spawn (do IO.wait gate.result!; pure i)
    checkEq "2 running" (← t.activeCount) 2
    checkEq "2 queued" (← t.queuedCount) 2
    let over ← t.spawn (pure 99 : IO Nat)
    check "past the queue: resolved at once, not dropped" (← IO.hasFinished over)
    check "with a saturation error" ((errText (← IO.wait over)).startsWith "blocking pool saturated")
    checkEq "no thread past maxThreads" (← t.liveCount) 2
    gate.resolve ()
    let mut got := []
    for h in held do
      if let some (.ok v) ← waitBounded h 5000 then got := got ++ [v]
    checkEq "queued legacy jobs run in order of submission" got [0, 1, 2, 3]
    discard <| t.drain 2000

  section_ "bounded pool: nested spawn on a saturated pool runs on the caller" do
    -- Every thread holds a job that spawns a child and waits for it. With a
    -- queue and no caller-runs, the children would wait for threads that
    -- never free up.
    let t ← Threads.new (keepAliveMs := 60000) (maxThreads := 2) (maxQueued := 4)
    let gate ← IO.Promise.new (α := Unit)
    let parents ← (List.range 2).mapM fun i => t.spawn do
      IO.wait gate.result!
      let child ← t.spawn (do
        let grandchild ← t.spawn (pure (i * 10) : IO Nat)
        IO.ofExcept (← IO.wait grandchild))
      IO.ofExcept (← IO.wait child)
    checkEq "pool saturated" (← t.liveCount, ← t.idleCount) (2, 0)
    gate.resolve ()
    let mut got := []
    for p in parents do
      got := got ++ [(← waitBounded p 5000).bind (·.toOption)]
    checkEq "no deadlock: every parent completes" got [some 0, some 10]
    check "children ran on their callers" ((← t.stats).callerRuns ≥ 2)
    checkEq "still 2 threads" (← t.liveCount) 2
    discard <| t.drain 2000

  section_ "bounded pool: edge admission with nested spawns (no deadlock)" do
    let t ← Threads.new (keepAliveMs := 60000) (maxThreads := 4) (maxQueued := 8)
    let stop ← IO.mkRef false
    let sampler ← sampleLive t stop
    let gate ← IO.Promise.new (α := Unit)
    let limit := 3
    -- Each admitted job spawns a child (which spawns a grandchild) and waits.
    let job (i : Nat) : IO Nat := do
      IO.wait gate.result!
      let child ← t.spawn (do
        IO.sleep 10
        let g ← t.spawn (pure (i + 100) : IO Nat)
        IO.ofExcept (← IO.wait g))
      IO.ofExcept (← IO.wait child)
    let mut admitted := #[]
    let mut refused := 0
    for i in [0:10] do
      match ← t.tryAdmit limit (job i) with
      | .ok task => admitted := admitted.push (i, task)
      | .error .busy => refused := refused + 1
      | .error .stopped => pure ()
    checkEq "edge admits up to its limit" admitted.size 3
    checkEq "the rest are refused" refused 7
    checkEq "edge jobs in flight" (← t.edgeCount) 3
    -- The reserve: work that is not edge admission still gets a thread.
    match ← t.trySpawn (pure 5 : IO Nat) with
    | .ok task => checkEq "reserve thread serves other work" ((← waitBounded task 2000).bind (·.toOption)) (some 5)
    | .error e => check "reserve thread serves other work" false (toString e)
    gate.resolve ()
    let mut ok := 0
    for (i, task) in admitted do
      if let some (.ok v) ← waitBounded task 5000 then
        if v == i + 100 then ok := ok + 1
    checkEq "every admitted job completes with its nested result" ok 3
    check "edge count back to 0" (← waitFor 2000 do return (← t.edgeCount) == 0)
    stop.set true
    let most ← IO.ofExcept (← IO.wait sampler)
    check "live never above maxThreads" (most ≤ 4) s!"saw {most}"
    -- Limit at maxThreads (no reserve): nested work still completes inline.
    let gate2 ← IO.Promise.new (α := Unit)
    let job2 (i : Nat) : IO Nat := do
      IO.wait gate2.result!
      IO.ofExcept (← IO.wait (← t.spawn (pure (i * 2) : IO Nat)))
    let mut tasks := #[]
    for i in [0:4] do
      if let .ok task ← t.tryAdmit 4 (job2 i) then tasks := tasks.push (i, task)
    checkEq "no reserve: 4 admitted" tasks.size 4
    check "fifth refused" (isBusy (← t.tryAdmit 4 (pure () : IO Unit)))
    gate2.resolve ()
    let mut ok2 := 0
    for (i, task) in tasks do
      if let some (.ok v) ← waitBounded task 5000 then
        if v == i * 2 then ok2 := ok2 + 1
    checkEq "no reserve: all complete" ok2 4
    discard <| t.drain 2000

  section_ "bounded pool: shutdown drains running and queued jobs" do
    let t ← Threads.new (keepAliveMs := 60000) (maxThreads := 1) (maxQueued := 3)
    let gate ← IO.Promise.new (α := Unit)
    let log ← IO.mkRef ([] : List Nat)
    let first ← t.trySpawn (do IO.wait gate.result!; log.modify (· ++ [0]))
    let queued ← (List.range 2).mapM fun i => t.trySpawn (log.modify (· ++ [i + 1]))
    checkEq "1 running, 2 queued" (← t.activeCount, ← t.queuedCount) (1, 2)
    let drained ← IO.asTask (prio := .dedicated) (t.drain 5000)
    check "stopped promptly" (← waitFor 1000 t.isStopped)
    check "no admission while draining" (isStopped (← t.trySpawn (pure () : IO Unit)))
    gate.resolve ()
    check "drain completes" (match ← waitBounded drained 5000 with | some (.ok true) => true | _ => false)
    checkEq "running and queued jobs all ran" (← log.get) [0, 1, 2]
    check "admitted tasks resolved" (first.isOk && queued.all (·.isOk))
    checkEq "all threads ended" (← t.liveCount) 0

  section_ "bounded pool: keep-alive and metrics" do
    let t ← Threads.new (keepAliveMs := 20) (maxThreads := 3)
    let _ ← IO.wait (← t.spawn (pure () : IO Unit))
    check "idle thread exits after keep-alive" (← waitFor 2000 do return (← t.liveCount) == 0)
    checkEq "idle 0" (← t.idleCount) 0
    let s ← t.stats
    checkEq "stats" (s.live, s.active, s.queued, s.edgeActive, s.stopped) (0, 0, 0, 0, false)
    checkEq "process-wide pool bounds" (blockingThreads.maxThreads, blockingThreads.maxQueued) (128, 1024)
    checkEq "default edge limit keeps a quarter in reserve" (blockingThreads.edgeLimit) 96
    checkEq "explicit edge limit" (blockingThreads.edgeLimit (some 10)) 10
    match ← trySpawnBlocking (pure 3 : IO Nat) with
    | .ok task => checkEq "trySpawnBlocking" ((← waitBounded task 2000).bind (·.toOption)) (some 3)
    | .error e => check "trySpawnBlocking" false (toString e)

  section_ "HTTP edge: 503 when the pool cannot take the request" do
    let t ← Threads.new (keepAliveMs := 60000) (maxThreads := 2) (maxQueued := 4)
    let gate ← IO.Promise.new (α := Unit)
    let svc := Service.ofRouter (Router.build! [
      Route.get "/hold" (fun _ => do IO.wait gate.result!; pure (Res.text "held")),
      Route.get "/ok" (fun _ => pure (Res.text "ok")),
      (Route.post "/echo" fun r => pure (Res.text s!"{r.body.size}")).limit 64])
    let h := svc.handlerOn t (some 1) (fun _ => pure ())
    let first ← IO.asTask (prio := .dedicated) (requestWith h "GET" "/hold")
    check "the first request holds the only edge slot" (← waitFor 2000 do return (← t.edgeCount) == 1)
    let r ← requestWith h "GET" "/ok"
    checkEq "over maxInFlight: 503" r.status 503
    checkEq "Retry-After: 1" (r.header? "retry-after") (some "1")
    checkEq "problem+json" (r.header? "content-type") (some "application/problem+json")
    check "problem detail" ((r.json?.bind fun j => (j.getObjValAs? Nat "status").toOption) == some 503)
    let r ← requestWith h "POST" "/echo" [] "hello"
    checkEq "a request with a body is refused before it is read" r.status 503
    let r ← requestWith h "HEAD" "/ok"
    checkEq "HEAD 503" r.status 503
    gate.resolve ()
    match ← waitBounded first 5000 with
    | some (.ok r) => checkEq "the held request completes" (r.status, r.body) (200, "held")
    | _ => check "the held request completes" false
    check "edge slot released" (← waitFor 2000 do return (← t.edgeCount) == 0)
    checkEq "admitted again" (← requestWith h "GET" "/ok").body "ok"
    checkEq "body route admitted" (← requestWith h "POST" "/echo" [] "hello").body "5"
    -- No free thread, even with edge slots to spare: 503.
    let gate2 ← IO.Promise.new (α := Unit)
    let fillers ← (List.range 2).mapM fun _ => t.spawn (IO.wait gate2.result!)
    check "pool full" (← waitFor 2000 do return (← t.activeCount) == 2)
    let wide := svc.handlerOn t (some 10) (fun _ => pure ())
    let r ← requestWith wide "GET" "/ok"
    checkEq "no free thread: 503" r.status 503
    checkEq "no free thread: Retry-After" (r.header? "retry-after") (some "1")
    checkEq "no thread started past maxThreads" (← t.liveCount) 2
    gate2.resolve ()
    for f in fillers do discard <| waitBounded f 2000
    check "threads free again" (← waitFor 2000 do return (← t.activeCount) == 0)
    checkEq "served again" (← requestWith wide "GET" "/ok").status 200
    t.shutdown
    let r ← requestWith wide "GET" "/ok"
    checkEq "stopped pool: 503" r.status 503
    check "stopped pool: says shutting down" ((r.body.splitOn "shutting down").length > 1) r.body
    discard <| t.awaitTermination 2000

  section_ "HTTP edge: transport limits" do
    let svc := Service.ofRouter (Router.build! [
      Route.get "/ok" (fun _ => pure (Res.text "ok")),
      (Route.post "/n" fun r => pure (Res.text s!"{r.body.size}")).limit 40])
    let many := (List.range 60).map fun i => (s!"X-H{i}", "v")
    let r ← request svc "GET" "/ok" many
    checkEq "60 headers: 431" r.status 431
    let big := [("X-Big-1", String.ofList (List.replicate 8000 'a')), ("X-Big-2", String.ofList (List.replicate 8000 'a')),
      ("X-Big-3", String.ofList (List.replicate 8000 'a')), ("X-Big-4", String.ofList (List.replicate 8000 'a')),
      ("X-Big-5", String.ofList (List.replicate 8000 'a'))]
    let r ← request svc "GET" "/ok" big
    checkEq "40 KB of headers: 431" r.status 431
    let r ← request svc "GET" "/ok" [("X-Long", String.ofList (List.replicate 9000 'a'))]
    check "a header value over 8 KiB is refused" (r.status == 431 || r.status == 400) s!"status {r.status}"
    checkEq "normal request still fine" (← request svc "GET" "/ok" [("Authorization", "Bearer x")]).status 200
    -- Many small chunks summing exactly to the limit, then one byte over.
    let chunks (n : Nat) := String.join ((List.range n).map fun _ => "1\r\na\r\n")
    let raw (n : Nat) := s!"POST /n HTTP/1.1\r\nHost: t\r\nConnection: close\r\nTransfer-Encoding: chunked\r\n\r\n{chunks n}0\r\n\r\n"
    checkEq "40 one-byte chunks: read whole" (parseReply (← sendRaw svc (raw 40).toUTF8)).body "40"
    checkEq "41 one-byte chunks: 413" (parseReply (← sendRaw svc (raw 41).toUTF8)).status 413

end Tests.BlockingPool
