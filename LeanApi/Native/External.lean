import LeanApi.Native.Postgres

/-! # External work: `ExternalImpl` and the three-phase runtime

```lean
-- impl/, never spec/: how the capability runs natively.
instance : ExternalImpl SimEngine where
  run draft progress := do
    discard <| progress.emit .compiling
    if ← progress.isCancelled then return .cancelled
    …
    return .ok output
```

A command that calls `External.run C request` (`LeanApi.Core.Capability`) runs in three phases,
on SQLite and on PostgreSQL alike (DDD v2 golden spec, section 2.2 and trade-off 13):

1. **Snapshot reads.** The flow runs in one read snapshot (no writer admission) up to its
   external call, actor resolution included (with a mutation's Origin and CSRF checks, so an
   unauthorized caller never reaches the service). The free monad is resumable: the rest of
   the flow after the call is an ordinary value. A flow that finishes without reaching the call
   answers from the snapshot. A flow that reaches a write (or a lock, a session or KDF step)
   before any external call runs whole in one writer transaction instead, where reaching the
   call is the runtime guard `op.write_before_external` (publication already rejects a write
   that comes before the call in the body).
2. **The external call**, outside any transaction and holding no connection: the
   capability's `ExternalImpl` (found by the capability's identity in the operation's
   bindings), its progress frames streamed to the client, `.timedOut` after
   `ExternalCap.timeoutMs`, and `.cancelled` when the client disconnects (the reporter's
   `isCancelled` turns true and no further frame is sent).
3. **Commit.** The rest of the flow runs under writer admission with the call's outcome, in one
   transaction: the actor is resolved again (live authority: a session revoked during the call
   is `401`), `Clock.now` is sampled here, and a domain error rolls everything back. Reads made
   before the call come from the snapshot taken before it.

The reply is negotiated on `Accept`: `text/event-stream` (SSE) or `application/x-ndjson`
streams `progress` frames and one terminal `result`/`error` frame carrying the buffered reply's
`status`, `body` and, for a framework failure, its precise `code` (`x-leanapp-error`), exactly as
`LeanContract/Fetch.mjs` decodes them; anything else gets one buffered reply (which cannot observe
a disconnect). A failure before the call (authorization, a domain error, a fault) is always a
plain reply.

`app%` binds every capability an operation uses (`f.uses`) to its `ExternalImpl` instance and
fails to compile when one is missing. -/
namespace LeanApi.Native
open Lean LeanApi LeanApi.Core LeanDb LeanDb.Model

/-! ## Implementations and their registry -/

/-- How capability `C` runs natively: given the request and a reporter for its progress, the
outcome. Supplied by the app's implementation (`impl/`), never by the spec. A long-running
implementation checks `isCancelled` between reports and stops early when it turns true (the
client left, or the call timed out); `emit` returns `false` from then on. -/
class ExternalImpl (C : Type) [ExternalCap C] where
  run : ExternalCap.Request C → ProgressReporter (ExternalCap.Progress C) → IO (ExternalOutcome C)

/-- What the runtime keeps of capability `C`: its implementation and the wire encoding of its
progress frames. -/
structure ExternalRunner (C : Type) [ExternalCap C] where
  run : ExternalCap.Request C → ProgressReporter (ExternalCap.Progress C) → IO (ExternalOutcome C)
  encodeProgress : ExternalCap.Progress C → Json

/- A binding is stored type-erased, so the bindings of several capabilities share one list, and is
recovered only at an `ExternalCap` instance with the same identity (`ExternalCap.identity`): the
same capability with the same request, response, progress and failure types. This is Lean's own
`Dynamic`/`TypeName` mechanism keyed by that fingerprint, as the in-memory mocks are
(`LeanApi.Memory.ExternalMock`). -/
@[instance_reducible] private unsafe def runnerTypeNameImpl (C : Type) [ExternalCap C] :
    TypeName (ExternalRunner C) :=
  TypeName.mk _ (.str `LeanApi.Native.ExternalBinding (ExternalCap.identity (C := C)).fingerprint)

@[implemented_by runnerTypeNameImpl]
private opaque runnerTypeName (C : Type) [ExternalCap C] : TypeName (ExternalRunner C)

/-- One capability bound to its implementation (`ExternalBinding.of C`). `app%` builds one per
capability an operation uses. -/
structure ExternalBinding where
  private mk ::
  /-- The capability's declaration (as in `f.uses`). -/
  capability : Lean.Name
  private runner : Dynamic

/-- Bind capability `C` to its `ExternalImpl` instance. -/
def ExternalBinding.of (C : Type) [ExternalCap C] [impl : ExternalImpl C]
    [progress : Ontology.Wire (ExternalCap.Progress C)] : ExternalBinding :=
  ⟨ExternalCap.name C, @Dynamic.mk _ (runnerTypeName C)
    ({ run := impl.run, encodeProgress := progress.codec.encode } : ExternalRunner C)⟩

/-- The runner bound for `C`, if any, recovered at `C`'s own types. -/
def ExternalBinding.runner? (bindings : List ExternalBinding) (C : Type) [ExternalCap C] :
    Option (ExternalRunner C) :=
  bindings.findSome? fun binding => @Dynamic.get? _ binding.runner (runnerTypeName C)

/-! ## Phase 2: the call -/

/-- Run capability `C` outside any transaction, on a thread of its own. Progress goes to `emit`
until the call ends; `clientGone` (polled every `pollMs`) reports a disconnect. The first of these
decides the outcome: the implementation's own outcome, the client gone (`.cancelled`), or
`ExternalCap.timeoutMs` elapsed (`.timedOut`). From a cancel or a timeout on the
implementation's `isCancelled` is true and its `emit` drops frames; its thread is told to stop
(`IO.cancel`) and is no longer waited for. An exception thrown by the implementation is
returned as such. -/
def callExternal {C : Type} [ExternalCap C] (runner : ExternalRunner C) (request : ExternalCap.Request C)
    (emit : ExternalCap.Progress C → IO Bool) (clientGone : IO Bool) (pollMs : Nat := 5) :
    IO (Except IO.Error (ExternalOutcome C)) := do
  let stopped ← IO.mkRef false
  let reporter : ProgressReporter (ExternalCap.Progress C) :=
    { emit := fun progress => do
        if ← stopped.get then return false
        emit progress
      isCancelled := stopped.get }
  let task ← IO.asTask (runner.run request reporter) .dedicated
  let deadline := (← IO.monoMsNow) + ExternalCap.timeoutMs (C := C)
  repeat
    if ← IO.hasFinished task then break
    if ← clientGone then
      stopped.set true
      IO.cancel task
      return .ok .cancelled
    if (← IO.monoMsNow) ≥ deadline then
      stopped.set true
      IO.cancel task
      return .ok .timedOut
    IO.sleep pollMs.toUInt32
  IO.wait task

/-! ## Phase 1: the snapshot run -/

/-- Where a command's snapshot run stopped: a value, a domain error, or what the runtime does
next (`R`): the call and the commit, or the whole flow in one transaction. -/
inductive Stage (E A R : Type) where
  | value (value : A)
  | error (error : E)
  | stop (next : R)

/-- Phase 1: interpret a command up to its external call. `read` answers a request from the
snapshot (`none`: a snapshot cannot answer it, so a write or another request that needs the
writer comes before any external call, and the run stops with `onWrite`). The external call
stops the run with `onExternal request resume`, where `resume` is the rest of the flow. The run
never returns the rest of the flow itself (a `Type 1` value): `R` is what the runtime does with
it, so the snapshot program can return it. -/
def advance {resources : Resources} {Scope E R : Type} {m : Type → Type u} [Monad m]
    (read : {B : Type} → RequestF resources Scope .command B → m (Option B)) (onWrite : R) :
    {A : Type} → Flow .command Scope E A resources →
      ({C : Type} → [ExternalCap C] → ExternalCap.Request C →
        (ExternalOutcome C → Flow .command Scope E A resources) → R) →
      m (Stage E A R)
  | _, .pure value, _ => pure (.value value)
  | _, .fail error, _ => pure (.error error)
  | _, .check _ decision error, _ => pure (match decision with
      | .isTrue proof => .value ⟨proof⟩
      | .isFalse _ => .error error)
  | _, .request (@RequestF.external _ _ C _ request), onExternal => pure (.stop (onExternal (C := C) request .pure))
  | _, .request req, _ => do
    match ← read req with
    | some value => pure (.value value)
    | none => pure (.stop onWrite)
  | _, .bind value next, onExternal => do
    match ← advance read onWrite value (fun request resume =>
        onExternal request (fun outcome => .bind (resume outcome) next)) with
    | .value result => advance read onWrite (next result) onExternal
    | .error error => pure (.error error)
    | .stop after => pure (.stop after)

private def sampleNow (env : Env) : Except (Contract.CallError E) Instant :=
  (Instant.ofEpochSeconds (Int.ofNat env.now)).mapError (fun _ => fault "clock.invalid")

/-- Phase 1 on SQLite: the clock and the storage reads, in the snapshot. -/
def snapshotRequest {s E} [IsSchema s] (env : Env) {B : Type} :
    RequestF (resources s) Unit .command B → ExceptT (Contract.CallError E) (Read s) (Option B)
  | .now => ExceptT.mk (pure ((sampleNow env).map some))
  | .storage req => match readOnlyRequest? req with
    | some query => do
      match ← (LeanDb.Native.queryRequest (s := s) (Scope := Unit) query).run with
      | .ok value => pure (some value)
      | .error why => throw (storageFault why)
    | none => pure none
  | _ => pure none

/-- Phase 1 on PostgreSQL: the clock and the storage reads, in the read-only snapshot. -/
def postgresSnapshotRequest {s E} [IsSchema s] (env : Env) {B : Type} :
    RequestF (resources s) Unit .command B →
      ExceptT (Contract.CallError E) (Program (LeanDb.Native.storageResources s) .query Unit) (Option B)
  | .now => ExceptT.mk (pure ((sampleNow env).map some))
  | .storage req => match readOnlyRequest? req with
    | some query => some <$> liftM (Program.request query)
    | none => pure none
  | _ => pure none

/-! ## Phase 3: the commit

The rest of the flow was built in the snapshot, at the snapshot's transaction index (`Unit`);
the writer runs a program for any index. The index is a phantom type (no value of a `Row Scope T`
or a request depends on it), and resuming the snapshot's rows in the writer is exactly the
three-phase contract (reads before the call come from the snapshot taken before it), so the
program is re-indexed by `rescope`. That is the one trusted step of this module: the kernel
knows nothing of `rescope` (it is opaque), and its implementation is the identity on values.
SQLite's writer runs its programs at `Unit` itself (`Txn.runPrepared`). -/

@[inline] private unsafe def rescopeImpl {F : Type → Type 1} {X Y : Type} (_fallback : F Y) (value : F X) : F Y :=
  unsafeCast value

/-- Trusted: `value`, read at transaction index `X`, at index `Y` (see the section comment);
`fallback` only inhabits the type. -/
@[implemented_by rescopeImpl]
private opaque rescope {F : Type → Type 1} {X Y : Type} (fallback : F Y) (value : F X) : F Y := fallback

/-! ## Replies -/

/-- How the client asked for the reply (`Accept`). -/
inductive Framing where
  | buffered
  | sse
  | ndjson
  deriving BEq, Repr

/-- `application/x-ndjson` when the client prefers it, `text/event-stream` when it accepts it
(as `Fetch.mjs` asks when it is given `onProgress`), else one buffered reply. -/
def framingOf (req : Req) : Framing :=
  if LeanApi.Http.prefersMedia req "application/x-ndjson" "application/json" &&
      LeanApi.Http.prefersMedia req "application/x-ndjson" "text/event-stream" then .ndjson
  else if LeanApi.Http.acceptsSse req then .sse
  else .buffered

/-- One frame (`progress`, `result` or `error`) in the stream's framing: an SSE event, or one
`{"event", "data"}` line. -/
def Framing.frame (framing : Framing) (event : String) (data : Json) : LeanApi.Http.SseEvent :=
  match framing with
  | .ndjson => .raw ((Json.mkObj [("event", .str event), ("data", data)]).compress ++ "\n")
  | _ => .json event data

/-- The terminal frame of a streamed command: the buffered reply's `status` and `body`, and the
precise framework `code` of its `x-leanapp-error` header when it has one (`storage.version_ahead`,
`request.cancelled`, …), which `Fetch.mjs` reads as it reads the header. -/
def terminalFrame (response : Res) : Json :=
  let fields := [("status", toJson response.status),
    ("body", (Json.parse response.bodyText).toOption.getD .null)]
  .mkObj (match response.header? "x-leanapp-error" with
    | some code => fields ++ [("code", .str code)]
    | none => fields)

private def vary (response : Res) : Res := response.addHeader "vary" "Accept"

/-- A reply, or a database fault the route answers (`databaseReplyAt`). -/
abbrev Answer := Except DbFault Res

/-- How often an idle stream probes its connection during the call. HTTP/1.1 lets a client
half-close, so the transport notices that the client left only when a write fails; while the
implementation sends no frame, the stream sends its heartbeat (an SSE comment, or an empty NDJSON
line, both ignored by clients) at this interval, so a disconnect cancels the call within about
two intervals. -/
def probeIntervalMs : Nat := 250

/-- Phases 2 and 3 for the call phase 1 reached: find the capability's runner, make the call
(streaming its progress when the client asked for a stream), then `commit` its outcome. A
stream ends with the terminal frame of the reply `commit` produced. -/
def callAndCommit {C : Type} [ExternalCap C] (externals : List ExternalBinding) (format : BodyFormat)
    (codecs : Contract.Http.Codecs) (framing : Framing) (request : ExternalCap.Request C)
    (commit : ExternalOutcome C → IO Answer) : IO Answer := do
  let failure := fun (code : String) => failureReply format codecs (fault code : Contract.CallError Empty)
  let some runner := ExternalBinding.runner? externals C
    | return .ok (failure "external.unavailable")
  match framing with
  | .buffered =>
    match ← callExternal runner request (fun _ => pure true) (pure false) with
    | .error _ => return .ok (failure "external.error")
    | .ok outcome => commit outcome
  | .sse | .ndjson =>
    let produce : LeanApi.Http.SseStream := fun writer => do
      let lastWrite ← IO.mkRef (← IO.monoMsNow)
      let emit := fun progress => do
        lastWrite.set (← IO.monoMsNow)
        writer.send (framing.frame "progress" (runner.encodeProgress progress))
      -- A disconnect shows only when a write fails: probe an idle connection.
      let heartbeat : LeanApi.Http.SseEvent := if framing == .ndjson then .raw "\n" else .keepalive
      let clientGone : IO Bool := do
        if ← writer.isClosed then return true
        let now ← IO.monoMsNow
        if now - (← lastWrite.get) ≥ probeIntervalMs then
          lastWrite.set now
          unless ← writer.send heartbeat do return true
        writer.isClosed
      let response ← try
          match ← callExternal runner request emit clientGone with
          | .error _ => pure (failure "external.error")
          | .ok outcome =>
            match ← commit outcome with
            | .ok response => pure response
            | .error fault => pure (databaseReplyAt format fault)
        catch _ => pure (failure "infrastructure.unavailable")
      discard <| writer.send (framing.frame (if response.status == 200 then "result" else "error")
        (terminalFrame response))
    let stream := if framing == .ndjson then Res.ndjson produce else Res.sse produce
    return .ok (stream.setHeader "cache-control" "private, no-store")

/-! ## SQLite -/

/-- A command with an external call, on SQLite, at an explicit route: the three phases (see the
module comment). `resolveSnapshot` resolves the actor in the snapshot (with a mutation's checks);
`resolve` resolves it again in the writer transaction. -/
def stagedCommandAt {s Actor I O E} [IsSchema s] (codecs : Contract.Http.Codecs) (binding : RouteBinding)
    (operation : LeanApi.Core.Operation .command Actor I O E)
    (requirements : operation.Requirements (resources s))
    (resolveSnapshot : Env → Req → Read s (Contract.CallResult (Actor Unit) E))
    (resolve : {Scope : Type} → Env → Req → Txn Scope s (Contract.CallError E) (Actor Scope))
    (externals : List ExternalBinding) : Published s :=
  TrustedAdapter.stagedCommandAt codecs operation.contract (operation.progressCodec.map (·.schema))
    (fun req input access => do
      let format := binding.format
      let reply := resultReplyAt format codecs operation.contract (fun _ => 422)
      let framing := framingOf req
      -- A write before any external call: the whole flow in one writer transaction.
      let whole : IO Answer := access.execute .writes fun env => Txn.bind
        (Txn.mapErr (fun error => reply (.error error))
          (commandFlowWithResources operation requirements resolve (fun env => commandAlgebra env) env req input))
        (fun output => .pure (reply (.ok output)))
      -- Phase 3: the rest of the flow under writer admission, actor resolved again.
      let commit := fun {C : Type} [ExternalCap C]
          (resume : ExternalOutcome C → Flow .command Unit E O (resources s)) (outcome : ExternalOutcome C) =>
        let atSnapshot : Env → Txn Unit s Res Res := fun env =>
          Txn.mapErr (fun error => reply (.error error)) (do
            let _ ← resolve (Scope := Unit) env req
            match ← Flow.run (commandAlgebra env) (resume outcome) with
            | .ok output => pure (reply (.ok output))
            | .error error => Txn.throw (.domain error))
        access.execute .writes fun env =>
          rescope (F := fun Scope => Txn Scope s Res Res) (Txn.throw (failureReply format codecs
            (fault "runtime.rescope" : Contract.CallError Empty))) (atSnapshot env)
      -- Phase 1: the snapshot, returning what happens next.
      let snapshot : Env → Read s (IO Answer) := fun env => do
        match ← resolveSnapshot env req with
        | .error error => return pure (.ok (reply (.error error)))
        | .ok actor =>
          let staged ← (advance (snapshotRequest env) whole (operation.bodyWithResources requirements actor input)
            (fun request resume => callAndCommit externals format codecs framing request (commit resume))).run
          return match staged with
            | .error error => pure (.ok (reply (.error error)))
            | .ok (.value output) => pure (.ok (reply (.ok output)))
            | .ok (.error error) => pure (.ok (reply (.error (.domain error))))
            | .ok (.stop next) => next
      match ← access.read snapshot with
      | .error fault => return .error fault
      | .ok next => return (← next).map vary)
    (fun _ => 422) binding

/-! ## PostgreSQL -/

/-- A command with an external call, on PostgreSQL, at an explicit route: the snapshot in one
read-only transaction (released before the call), the call holding no connection, then the
commit in one transaction that any typed failure aborts. -/
def stagedCommandPostgresAt {s Actor I O E} [IsSchema s] (codecs : Contract.Http.Codecs) (binding : RouteBinding)
    (operation : LeanApi.Core.Operation .command Actor I O E)
    (requirements : operation.Requirements (resources s)) (actor : PostgresActor s Actor E)
    (externals : List ExternalBinding) : PostgresEndpoint :=
  fun pool fresh req revisions => do
    let contract := operation.contract
    let format := binding.format
    let reply := resultReplyAt format codecs contract (fun _ => 422)
    match inputFromRequest codecs binding contract req with
    | .error response => return .ok (vary response)
    | .ok input =>
      let framing := framingOf req
      -- A write before any external call: the whole flow in one transaction.
      let whole : IO Answer := commandPostgresAt codecs binding operation requirements actor pool fresh req revisions
      -- Phase 3: the rest of the flow in one transaction, actor resolved again.
      let commit := fun {C : Type} [ExternalCap C]
          (resume : ExternalOutcome C → Flow .command Unit E O (resources s)) (outcome : ExternalOutcome C) => do
        let atSnapshot : Env → Program (LeanDb.Native.storageResources s) .command Unit (Contract.CallResult O E) :=
          fun env => do
            match ← actor (Scope := Unit) (access := .command) env req true with
            | .error error => return .error error
            | .ok _ =>
              let result ← (Flow.run (postgresCommandAlgebra env) (resume outcome)).run
              return match result with
                | .error error => .error error
                | .ok value => value.mapError Contract.CallError.domain
        let result ← pool.transaction do
          let env ← liftM fresh
          match ← LeanDb.Postgres.runCommand (
              rescope (F := fun Scope => Program (LeanDb.Native.storageResources s) .command Scope (Contract.CallResult O E))
                (pure (.error (fault "runtime.rescope"))) (atSnapshot env)) with
          | .error err => pure (.abort (storageFault err : Contract.CallError E))
          | .ok (.error err) => pure (.abort err)
          | .ok (.ok output) => pure (.commit output)
        return match result with
          | .error err => postgresFaultReply format codecs err.toDbFault
          | .ok result => .ok (reply result)
      -- Phase 1: the snapshot, returning what happens next.
      let snapshot : Env → Program (LeanDb.Native.storageResources s) .query Unit (IO Answer) := fun env => do
        match ← actor (Scope := Unit) (access := .query) env req true with
        | .error error => return pure (.ok (reply (.error error)))
        | .ok resolved =>
          let staged ← (advance (postgresSnapshotRequest env) whole
            (operation.bodyWithResources requirements resolved input)
            (fun request resume => callAndCommit externals format codecs framing request (commit resume))).run
          return match staged with
            | .error error => pure (.ok (reply (.error error)))
            | .ok (.value output) => pure (.ok (reply (.ok output)))
            | .ok (.error error) => pure (.ok (reply (.error (.domain error))))
            | .ok (.stop next) => next
      let read ← pool.withReadOnlyConn do
        let env ← liftM fresh
        LeanDb.Postgres.runQuery (snapshot env)
      match read with
      | .error err => return (postgresFaultReply format codecs err.toDbFault).map vary
      | .ok (.error fault) => return .ok (vary (reply (.error (storageFault fault))))
      | .ok (.ok next) => return (← next).map vary

end LeanApi.Native
