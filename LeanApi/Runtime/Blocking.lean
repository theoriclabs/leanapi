/-
  Blocking work off the async threads (DESIGN §5.2).

  A `Worker` owns one OS thread that runs submitted jobs in order. Use one
  for a SQLite writer (single-writer discipline), or a `Pool` of them for
  read-only connections. `submit` fails fast with `.busy` when `capacity`
  jobs are already waiting: backpressure instead of unbounded queues.

  `spawnBlocking` runs a job on a process-wide, bounded set of reusable
  `Threads`: the server admits each request's app there (`tryAdmit`, 503 when
  saturated), and `timeout` runs its inner app there. See "Reusable threads".
-/
import Std.Sync

namespace LeanApi

inductive SubmitError where
  | busy
  | stopped
  deriving Repr, BEq

instance : ToString SubmitError := ⟨fun | .busy => "work queue full" | .stopped => "worker stopped"⟩

private structure Job where
  run : IO Unit

structure Worker where
  private queue : Std.CloseableChannel Job
  private pending : IO.Ref Nat
  private begun : IO.Ref Nat
  capacity : Nat
  private thread : Task (Except IO.Error Unit)

namespace Worker

/-- Waiting jobs, excluding the active callback. Observation only; useful for
deterministic admission tests and queue instrumentation. -/
def queued (w : Worker) : IO Nat := w.pending.get

/-- Number of callbacks admitted to the worker, including the active callback. -/
def startedJobs (w : Worker) : IO Nat := w.begun.get

partial def start (capacity : Nat := 256) : IO Worker := do
  let queue ← Std.CloseableChannel.new (α := Job)
  let pending ← IO.mkRef 0
  let begun ← IO.mkRef 0
  let sync := queue.sync
  let rec loop : IO Unit := do
    match ← sync.recv with
    | none => pure ()
    | some job =>
      pending.modify (· - 1)
      begun.modify (· + 1)
      try job.run catch _ => pure ()
      loop
  let thread ← IO.asTask loop .dedicated
  return { queue, pending, begun, capacity, thread }

/-- Run `act` on the worker thread and wait for its result. -/
def run (w : Worker) (act : IO α) : IO (Except SubmitError α) := do
  let n ← w.pending.modifyGet fun n => (n, n + 1)
  if n ≥ w.capacity then
    w.pending.modify (· - 1)
    return .error .busy
  let promise ← IO.Promise.new (α := Except IO.Error α)
  let job : Job := ⟨do
    let r ← act.toBaseIO
    promise.resolve r⟩
  match ← (w.queue.sync.send job).toBaseIO with
  | .error _ =>
    w.pending.modify (· - 1)
    return .error .stopped
  | .ok () =>
    match ← IO.wait promise.result! with
    | .ok a => return .ok a
    | .error e => throw e

/-- `run`, throwing on backpressure. -/
def run! (w : Worker) (act : IO α) : IO α := do
  match ← w.run act with
  | .ok a => pure a
  | .error e => throw (IO.userError (toString e))

def stop (w : Worker) : IO Unit := do
  try w.queue.close catch _ => pure ()
  let _ ← IO.wait w.thread

end Worker

/-- A fixed set of workers; jobs go round-robin. -/
structure Pool where
  workers : Array Worker
  next : IO.Ref Nat

def Pool.start (n : Nat) (capacity : Nat := 256) : IO Pool := do
  let ws ← (List.range (max n 1)).toArray.mapM fun _ => Worker.start capacity
  return { workers := ws, next := ← IO.mkRef 0 }

def Pool.run (p : Pool) (act : IO α) : IO (Except SubmitError α) := do
  let i ← p.next.modifyGet fun i => (i, i + 1)
  match p.workers[i % p.workers.size]? with
  | some w => w.run act
  | none => return .error .stopped

def Pool.stop (p : Pool) : IO Unit := p.workers.forM Worker.stop

/-! ## Reusable threads

A bounded set of reusable threads (as Tokio's `spawn_blocking`). At most
`maxThreads` threads are alive at once, counting threads that wait idle in
keep-alive; at most `maxQueued` admitted jobs wait for a thread, first in first
out. A thread that finishes a job takes the oldest queued job before it goes
idle.

Three ways in:

* `tryAdmit limit` is the HTTP edge (`Service.handlerOn`). It runs a job only on
  a thread that is free now (idle, or new under `maxThreads`) and only while
  fewer than `limit` admitted jobs are in flight. It never queues; `.busy`
  becomes a 503. A `limit` below `maxThreads` keeps the remaining threads for
  work the requests start themselves.
* `trySpawn`: idle thread, else a new thread, else the queue, else `.busy`;
  `.stopped` after `shutdown`.
* `spawn` (and `spawnBlocking`) never refuses silently and never starts a
  thread past `maxThreads`. It places a job as `trySpawn` does, with one
  difference: when called from one of the pool's own threads while every
  thread is busy, it runs the job on the calling thread (caller-runs). Past a
  full queue, or after `shutdown`, the task holds an error.

Caller-runs is what makes nesting safe. The server runs each request on a pool
thread, and `timeout` (and SSE, and handlers) spawn more work from there and
wait for it. With a hard cap and a queue, every thread could hold a request
waiting for a nested job that sits in the queue behind them: a deadlock.
A pool thread never waits on a queued job it spawned, because it never queues
one: the job gets a thread now or runs inline. Under saturation `timeout`
therefore cannot cut a request short (its inner app ran inline); it still
answers. Callers that wait on `trySpawn` from inside a pool job can still
deadlock this way and should use `spawn`.
-/

/-- A job for a pooled thread. `run` does the work and returns the
    completion (resolving the caller's promise), which the thread performs
    after its own bookkeeping, so the pool's counters are settled by the
    time a caller sees the result. `edge`: admitted by `tryAdmit`. -/
private structure PoolJob where
  run : BaseIO (BaseIO Unit)
  edge : Bool := false

instance : Nonempty PoolJob := ⟨{ run := pure (pure ()) }⟩

/-- Where an idle thread waits for its next job. A native mutex and
    condition variable: waiting on a `Task` instead would wake every idle
    thread each time any task in the program finishes. -/
private structure Mailbox where
  /-- `some (some job)`: run `job`; `some none`: exit; `none`: nothing yet. -/
  next : Std.Mutex (Option (Option PoolJob))
  ready : Std.Condvar
  deriving Nonempty

namespace Mailbox

private def new : BaseIO Mailbox :=
  return { next := ← Std.Mutex.new none, ready := ← Std.Condvar.new }

private def put (m : Mailbox) (v : Option PoolJob) : BaseIO Unit := do
  m.next.atomically (set (some v))
  m.ready.notifyOne

/-- Wait for the next job; `none` means exit. -/
private def take (m : Mailbox) : BaseIO (Option PoolJob) :=
  m.next.atomicallyOnce m.ready (return (← get).isSome) do
    let v ← get
    set (none : Option (Option PoolJob))
    return v.join

end Mailbox

private structure Idle where
  box : Mailbox
  since : Nat
  deriving Nonempty

private structure ThreadsState where
  /-- Oldest first. -/
  idle : Array Idle := #[]
  /-- A reaper thread is running; always so while `idle` is non-empty. -/
  reaping : Bool := false
  /-- Threads started and not yet exited (running, idle or exiting). -/
  live : Nat := 0
  /-- Threads given a job and not yet done with it. -/
  active : Nat := 0
  /-- Jobs admitted by `tryAdmit` and not yet done. -/
  edge : Nat := 0
  /-- Admitted jobs waiting for a thread. Non-empty only while every thread
      is busy (`live = maxThreads`, `idle` empty). -/
  queue : Std.Queue PoolJob := .empty
  queued : Nat := 0
  /-- `shutdown` ran: nothing new is admitted. -/
  stopped : Bool := false
  /-- Thread ids of this pool's threads, for caller-runs. -/
  tids : Array UInt64 := #[]
  started : Nat := 0
  rejected : Nat := 0
  callerRuns : Nat := 0
  deriving Nonempty

/-- Threads for blocking jobs, reused between jobs and bounded (see the
    section comment above). A thread idle for over `keepAliveMs` exits. The
    runtime waits for every dedicated thread before the program exits, so a
    program that used these exits up to `keepAliveMs` late, or at once after
    `releaseIdle` (or `shutdown`). Besides its `maxThreads` workers a pool
    runs at most one reaper thread while some worker is idle. -/
structure Threads where
  private state : Std.Mutex ThreadsState
  keepAliveMs : Nat
  /-- Upper bound on live threads, idle ones included. At least 1. -/
  maxThreads : Nat
  /-- Upper bound on admitted jobs waiting for a thread. -/
  maxQueued : Nat
  deriving Nonempty

/-- A snapshot of a pool's counters, taken under its lock. -/
structure Threads.Stats where
  /-- Threads alive: running a job, idle, or exiting. -/
  live : Nat
  /-- Threads running a job. -/
  active : Nat
  /-- Threads waiting for a job. -/
  idle : Nat
  /-- Admitted jobs waiting for a thread. -/
  queued : Nat
  /-- `tryAdmit` jobs in flight. -/
  edgeActive : Nat
  maxThreads : Nat
  maxQueued : Nat
  stopped : Bool
  /-- Threads started over the pool's life. -/
  started : Nat
  /-- Submissions refused as busy (`.busy`, or a saturation error from `spawn`). -/
  rejected : Nat
  /-- `spawn` jobs run inline on a saturated pool's own calling thread. -/
  callerRuns : Nat
  deriving Repr, BEq, Inhabited

namespace Threads

/-- `maxThreads` (default 128) and `maxQueued` (default 1024) bound the pool;
    see the section comment. -/
def new (keepAliveMs : Nat := 1000) (maxThreads : Nat := 128) (maxQueued : Nat := 1024) :
    BaseIO Threads := do
  return { state := ← Std.Mutex.new {}, keepAliveMs, maxThreads := max 1 maxThreads, maxQueued }

/-- The edge admission limit: `maxInFlight`, or by default three quarters of
    the pool (96 of 128), leaving a quarter for work that requests start
    themselves. At least 1. -/
def edgeLimit (t : Threads) (maxInFlight : Option Nat := none) : Nat :=
  max 1 (maxInFlight.getD (t.maxThreads - t.maxThreads / 4))

/-- End the threads idle for over `keepAliveMs`, checking at most every
    100 ms, until none is idle. -/
private def reap (t : Threads) : BaseIO Unit := do
  let tick := max 1 (min 100 t.keepAliveMs)
  repeat
    IO.sleep tick.toUInt32
    let now ← IO.monoMsNow
    let (expired, done) ← t.state.atomically do
      let s ← get
      let n := (s.idle.toList.takeWhile (now - ·.since > t.keepAliveMs)).length
      let idle := s.idle.extract n s.idle.size
      set { s with idle, reaping := !idle.isEmpty }
      return (s.idle.extract 0 n, idle.isEmpty)
    for e in expired do e.box.put none
    if done then break

private inductive After where
  | run (job : PoolJob)
  | idle (startReaper : Bool)
  | exit

/-- Run `first`, then take queued jobs, then wait idle for the next one. The
    most recently idle thread is reused first, so surplus threads age out. -/
private def work (t : Threads) (first : PoolJob) : BaseIO Unit := do
  let box ← Mailbox.new
  let tid ← IO.getTID
  t.state.atomically (modify fun s => { s with tids := s.tids.push tid })
  let mut job := first
  repeat
    let finish ← job.run
    let edge := job.edge
    let now ← IO.monoMsNow
    let next ← t.state.atomically do
      let s ← get
      let s := if edge then { s with edge := s.edge - 1 } else s
      match s.queue.dequeue? with
      | some (j, queue) =>
        set { s with queue, queued := s.queued - 1 }
        return After.run j
      | none =>
        if s.stopped then
          set { s with active := s.active - 1, live := s.live - 1, tids := s.tids.erase tid }
          return .exit
        else
          set { s with active := s.active - 1, idle := s.idle.push { box, since := now }, reaping := true }
          return .idle !s.reaping
    finish
    match next with
    | .run j => job := j
    | .exit => break
    | .idle startReaper =>
      if startReaper then discard <| IO.asTask (reap t) .dedicated
      match ← box.take with
      | some j => job := j
      | none =>
        t.state.atomically (modify fun s => { s with live := s.live - 1, tids := s.tids.erase tid })
        break

private inductive Mode where
  /-- `tryAdmit`: a free thread now, under the edge limit; never queue. -/
  | admit (limit : Nat)
  /-- `trySpawn`: may queue. -/
  | try
  /-- `spawn`: may queue; caller-runs on the pool's own threads. -/
  | legacy

private inductive Placement where
  | reuse (box : Mailbox)
  | fresh
  | queued
  | inline
  | refuse (e : SubmitError)

/-- Decide where `job` runs, updating the counters. Pure, run under the lock. -/
private def place (t : Threads) (s : ThreadsState) (job : PoolJob) (mode : Mode) (tid : UInt64) :
    Placement × ThreadsState :=
  let own := s.tids.contains tid
  let legacy := match mode with | .legacy => true | _ => false
  let refuse (e : SubmitError) := (Placement.refuse e, { s with rejected := s.rejected + 1 })
  if s.stopped then
    -- Draining: jobs already running may still finish their nested work.
    if legacy && own then (.inline, { s with callerRuns := s.callerRuns + 1 })
    else (.refuse .stopped, s)
  else
    match mode with
    | .admit limit =>
      if s.edge ≥ limit then refuse .busy
      else match s.idle.back? with
        | some w => (.reuse w.box, { s with idle := s.idle.pop, active := s.active + 1, edge := s.edge + 1 })
        | none =>
          if s.live < t.maxThreads then
            (.fresh, { s with live := s.live + 1, active := s.active + 1, edge := s.edge + 1,
                              started := s.started + 1 })
          else refuse .busy
    | _ =>
      match s.idle.back? with
      | some w => (.reuse w.box, { s with idle := s.idle.pop, active := s.active + 1 })
      | none =>
        if s.live < t.maxThreads then
          (.fresh, { s with live := s.live + 1, active := s.active + 1, started := s.started + 1 })
        else if legacy && own then (.inline, { s with callerRuns := s.callerRuns + 1 })
        else if s.queued < t.maxQueued then
          (.queued, { s with queue := s.queue.enqueue job, queued := s.queued + 1 })
        else refuse .busy

private def submit (t : Threads) (job : PoolJob) (mode : Mode) : BaseIO (Except SubmitError Unit) := do
  let tid ← IO.getTID
  let p ← t.state.atomically do
    let (p, s) := place t (← get) job mode tid
    set s
    return p
  match p with
  | .reuse box => box.put (some job); return .ok ()
  | .fresh => discard <| IO.asTask (work t job) .dedicated; return .ok ()
  | .queued => return .ok ()
  | .inline => let finish ← job.run; finish; return .ok ()
  | .refuse e => return .error e

private def mkJob (act : IO α) (edge : Bool) : BaseIO (PoolJob × Task (Except IO.Error α)) := do
  let done ← IO.Promise.new
  let job : PoolJob := { run := do let r ← act.toBaseIO; return done.resolve r, edge }
  return (job, done.result?.map fun
    | some r => r
    | none => .error (.userError "blocking job was dropped"))

/-- Run `act` on a pooled thread: an idle one, else a new one under
    `maxThreads`, else after the queued jobs when fewer than `maxQueued`
    wait. Otherwise `.busy`; after `shutdown`, `.stopped`. -/
def trySpawn (t : Threads) (act : IO α) : BaseIO (Except SubmitError (Task (Except IO.Error α))) := do
  let (job, task) ← mkJob act false
  return (← t.submit job .try).map fun () => task

/-- Edge admission: run `act` only on a thread free now, and only while fewer
    than `limit` admitted jobs are in flight. Never queues. -/
def tryAdmit (t : Threads) (limit : Nat) (act : IO α) :
    BaseIO (Except SubmitError (Task (Except IO.Error α))) := do
  let (job, task) ← mkJob act true
  return (← t.submit job (.admit limit)).map fun () => task

/-- Whether `tryAdmit limit` would admit now (racy; for refusing before
    reading a request body). -/
def admissible (t : Threads) (limit : Nat) : BaseIO (Except SubmitError Unit) :=
  t.state.atomically do
    let s ← get
    if s.stopped then return .error .stopped
    if s.edge ≥ limit || (s.idle.isEmpty && s.live ≥ t.maxThreads) then return .error .busy
    return .ok ()

/-- Run `act` on a pooled thread. The task holds its outcome. Never starts a
    thread past `maxThreads`: on a saturated pool the job waits in the queue,
    or runs on the calling thread when that is one of the pool's own, or (the
    queue full) the task holds a "blocking pool saturated" error. After
    `shutdown` it holds "blocking pool stopped", except on the pool's own
    threads, where the job runs inline so draining work can finish. -/
def spawn (t : Threads) (act : IO α) : BaseIO (Task (Except IO.Error α)) := do
  let (job, task) ← mkJob act false
  match ← t.submit job .legacy with
  | .ok () => return task
  | .error .busy => return .pure (.error (.userError
      s!"blocking pool saturated: {t.maxThreads} threads busy and {t.maxQueued} jobs queued"))
  | .error .stopped => return .pure (.error (.userError "blocking pool stopped"))

/-- End every idle thread now, so that the program can exit at once. The pool
    still admits work afterwards. -/
def releaseIdle (t : Threads) : BaseIO Unit := do
  let idle ← t.state.atomically do
    let s ← get
    set { s with idle := #[] }
    return s.idle
  for i in idle do i.box.put none

/-- Stop admitting (`trySpawn`/`tryAdmit` answer `.stopped`, `spawn` an error
    task) and end the idle threads. Running and queued jobs still finish;
    each thread exits when no queued job is left. -/
def shutdown (t : Threads) : BaseIO Unit := do
  let idle ← t.state.atomically do
    let s ← get
    set { s with stopped := true, idle := #[] }
    return s.idle
  for i in idle do i.box.put none

def stats (t : Threads) : BaseIO Stats := t.state.atomically do
  let s ← get
  return { live := s.live, active := s.active, idle := s.idle.size, queued := s.queued,
           edgeActive := s.edge, maxThreads := t.maxThreads, maxQueued := t.maxQueued,
           stopped := s.stopped, started := s.started, rejected := s.rejected,
           callerRuns := s.callerRuns }

/-- Threads waiting for a job. -/
def idleCount (t : Threads) : BaseIO Nat := t.state.atomically (return (← get).idle.size)
/-- Threads running a job. -/
def activeCount (t : Threads) : BaseIO Nat := t.state.atomically (return (← get).active)
/-- Admitted jobs waiting for a thread. -/
def queuedCount (t : Threads) : BaseIO Nat := t.state.atomically (return (← get).queued)
/-- Threads alive (running, idle or exiting); never above `maxThreads`. -/
def liveCount (t : Threads) : BaseIO Nat := t.state.atomically (return (← get).live)
/-- `tryAdmit` jobs in flight. -/
def edgeCount (t : Threads) : BaseIO Nat := t.state.atomically (return (← get).edge)
def isStopped (t : Threads) : BaseIO Bool := t.state.atomically (return (← get).stopped)

/-- Poll (every 5 ms) until `p` holds of the counters or `timeoutMs` passes. -/
private def awaitStats (t : Threads) (timeoutMs : Nat) (p : Stats → Bool) : BaseIO Bool := do
  let deadline := (← IO.monoMsNow) + timeoutMs
  repeat
    if p (← t.stats) then return true
    if (← IO.monoMsNow) ≥ deadline then return false
    IO.sleep 5
  return false

/-- Wait until no job runs or waits (at most `timeoutMs`); true if so. -/
def awaitQuiescent (t : Threads) (timeoutMs : Nat) : BaseIO Bool :=
  t.awaitStats timeoutMs fun s => s.active == 0 && s.queued == 0

/-- Wait until every thread has exited (at most `timeoutMs`); true if so.
    Only reached after `shutdown` or `releaseIdle`, or once keep-alive ends. -/
def awaitTermination (t : Threads) (timeoutMs : Nat) : BaseIO Bool :=
  t.awaitStats timeoutMs fun s => s.live == 0

/-- Graceful drain: optionally stop admitting, wait (at most `timeoutMs`) for
    running and queued jobs, then end idle threads (and, when stopping, wait
    for every thread to exit). True when everything finished in time.

    With `stopAdmitting := false` the pool keeps admitting, so nested work of
    jobs still running (SSE cleanup, `timeout` inner apps) is not refused;
    `serve` drains the process-wide pool this way, which also lets a process
    serve again afterwards. -/
def drain (t : Threads) (timeoutMs : Nat := 10000) (stopAdmitting : Bool := true) : BaseIO Bool := do
  let start ← IO.monoMsNow
  if stopAdmitting then t.shutdown
  let quiet ← t.awaitQuiescent timeoutMs
  t.releaseIdle
  if stopAdmitting then
    let left := timeoutMs - ((← IO.monoMsNow) - start)
    return quiet && (← t.awaitTermination left)
  return quiet

end Threads

/-- The threads behind `spawnBlocking` and the HTTP edge. Bounded at 128
    threads and 1024 queued jobs; a deployment may change the bounds with
    the environment variables `LEANAPI_MAX_BLOCKING_THREADS` and
    `LEANAPI_MAX_BLOCKING_QUEUE`, read once at startup (the pool is
    process-wide and exists before `serve` runs). -/
initialize blockingThreads : Threads ← do
  let env (k : String) (d : Nat) : IO Nat := return ((← IO.getEnv k).bind String.toNat?).getD d
  Threads.new (maxThreads := ← env "LEANAPI_MAX_BLOCKING_THREADS" 128)
    (maxQueued := ← env "LEANAPI_MAX_BLOCKING_QUEUE" 1024)

/-- Run blocking `IO` (SQLite, FFI, CPU-heavy work) on a reused thread
    that no async task shares. Bounded: see `Threads.spawn`. -/
def spawnBlocking (act : IO α) : BaseIO (Task (Except IO.Error α)) :=
  blockingThreads.spawn act

/-- `Threads.trySpawn` on the process-wide pool. -/
def trySpawnBlocking (act : IO α) : BaseIO (Except SubmitError (Task (Except IO.Error α))) :=
  blockingThreads.trySpawn act

end LeanApi
