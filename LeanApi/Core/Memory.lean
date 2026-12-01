import LeanApi.Core.Principal

/-! # Operations in memory

The reference runner for operations: LeanDB's in-memory backend (`LeanDb.Model.Memory`)
answers the embedded storage requests, and this module adds the operation state around its
store: the clock, the sessions started, the KDF work done (a deterministic TEST KDF, not
a cryptographic one), and the external calls made (answered by typed mocks,
`ExternalMock.of C handler`). A command's domain error discards every write, as a native
transaction rolls back; a storage fault aborts the run. It is a test and reference backend,
not a proof of the native runtime's behavior.

A command that calls `External.run` runs in three phases, as the native runtime does:

1. snapshot reads, up to the external call; a write there is the fault
   `op.write_before_external`;
2. the external call, outside any transaction (the mock); other writers may commit meanwhile
   (`command (during := …)` simulates them);
3. the continuation, on the store as it is after the call: `Clock.now` reads its clock, and
   its writes commit. A second external call is the fault `op.multiple_external`. -/

namespace LeanApi.Memory
open Ontology LeanDb.Model LeanApi.Core

/-- Why the reference runner aborted a run (never a domain error). -/
inductive Fault where
  /-- LeanDB's in-memory backend faulted. -/
  | storage (fault : LeanDb.Model.Memory.Fault)
  /-- The operation broke a runtime rule (`op.write_before_external`, `op.multiple_external`),
  or called a capability with no mock (`external.unavailable`). -/
  | operation (code : String) (detail : String := "")
  deriving Repr

def Fault.code : Fault → String
  | .storage fault => fault.code
  | .operation code _ => code

/-! ## Typed mocks for external capabilities -/

/- A mock is stored type-erased, so mocks of several capabilities share one list, and is
recovered only at an `ExternalCap` instance with the same identity: the same capability with
the same request, response, progress and failure types (`CapabilityIdentity.fingerprint`).
This is Lean's own `Dynamic`/`TypeName` mechanism, keyed by that fingerprint. -/
@[instance_reducible] private unsafe def mockTypeNameImpl (C : Type) [ExternalCap C] :
    TypeName (ExternalCap.Request C → ExternalOutcome C) :=
  TypeName.mk _ (.str `LeanApi.Memory.ExternalMock (ExternalCap.identity (C := C)).fingerprint)

@[implemented_by mockTypeNameImpl]
private opaque mockTypeName (C : Type) [ExternalCap C] : TypeName (ExternalCap.Request C → ExternalOutcome C)

/-- How capability `C` answers in memory: a typed handler, built with `ExternalMock.of`. -/
structure ExternalMock where
  private mk ::
  capability : Lean.Name
  private handler : Dynamic

/-- Answer capability `C`'s requests with `handler` (`.ok`, `.failed`, `.timedOut`, `.cancelled`). -/
def ExternalMock.of (C : Type) [ExternalCap C] (handler : ExternalCap.Request C → ExternalOutcome C) :
    ExternalMock :=
  ⟨ExternalCap.name C, @Dynamic.mk _ (mockTypeName C) handler⟩

/-- The answer of the first mock registered for `C`, if any. -/
def ExternalMock.answer? (mocks : List ExternalMock) {C : Type} [ExternalCap C]
    (request : ExternalCap.Request C) : Option (ExternalOutcome C) :=
  mocks.findSome? fun mock => (@Dynamic.get? _ mock.handler (mockTypeName C)).map (· request)

/-! ## The store and the algebra -/

/-- LeanDB's store, with the operation state around it. -/
structure Store where
  now : Instant
  storage : LeanDb.Model.Memory.Store := {}
  /-- Profile keys of sessions started, in order (the reference backend has no tokens). -/
  sessions : List String := []
  /-- KDF evaluations performed (hash or verify, including decision-2 dummy work). -/
  kdfRuns : Nat := 0
  /-- How external capabilities answer (`ExternalMock.of`). -/
  externals : List ExternalMock := []
  /-- External calls made, by capability, in order. -/
  externalCalls : List Lean.Name := []

abbrev Engine := StateT Store (Except Fault)

variable {resources : Resources}

/-- Run one step of LeanDB's in-memory backend on the store. -/
def onStorage (step : LeanDb.Model.Memory.Engine A) : Engine A := do
  let store ← get
  match step.run store.storage with
  | .ok (value, after) =>
    set { store with storage := after }
    pure value
  | .error fault => throw (.storage fault)

/-- The row with this identity, if any (tests build actors from it). -/
def lookup [Entity T] (ref : Ref T) : Engine (Option (Row Scope T)) :=
  onStorage (LeanDb.Model.Memory.lookup ref)

/-- Rows of one entity in the store. -/
def rowCount (store : Store) (entity : String) : Nat :=
  (store.storage.rows.filter (·.1.entity.name == entity)).length

/-- TEST KDF, not cryptographic: a deterministic stand-in so the reference backend can store
and verify `PasswordHash`es. Native runtimes use their real KDF (scrypt under `KDFGate`). -/
def testKdf (password : Password) : String :=
  "memory-test-kdf$" ++ toString (hash ("leanapi-memory-salt" ++ password.value))

private def runKdf (password : Password) : Engine String := do
  modify fun store => { store with kdfRuns := store.kdfRuns + 1 }
  return testKdf password

/-- One external call: the mock's answer, recorded in `externalCalls`. -/
def callExternal {C : Type} [ExternalCap C] (request : ExternalCap.Request C) : Engine (ExternalOutcome C) := do
  let store ← get
  let some outcome := ExternalMock.answer? (C := C) store.externals request
    | throw (.operation "external.unavailable" s!"no mock for {ExternalCap.name C}")
  set { store with externalCalls := store.externalCalls ++ [ExternalCap.name C] }
  return outcome

def request : RequestF resources Scope k A → Engine A
  | .now => do return (← get).now
  | .storage req => onStorage (LeanDb.Model.Memory.request req)
  | .hashPassword password => do return Trusted.passwordHash (← runKdf password)
  | @RequestF.verifyCredential _ _ T C instT instC _credentials link profile password => do
    let _ : Entity T := instT
    let _ : Entity C := instC
    -- Decision 2: the same KDF work whether or not the profile exists.
    let candidate ← runKdf password
    match profile with
    | none => return none
    | some row =>
      let credentials ← onStorage (LeanDb.Model.Memory.entityRows (Scope := Scope) (T := C))
      let accepted := credentials.any fun credential =>
        link.profile.get credential.value == row.id &&
          Trusted.passwordHashText (link.hash.get credential.value) == candidate
      return if accepted then some row.id else none
  | @RequestF.startSession _ _ T instT _storage _authentication profile => do
    let _ : Entity T := instT
    modify fun store => { store with sessions := store.sessions ++ [profile.key] }
    return Trusted.session profile
  | @RequestF.external _ _ C _ req => callExternal (C := C) req

def algebra : Algebra Engine k Scope resources := ⟨request⟩

/-- Run a read-only flow on a snapshot. -/
def read (flow : Flow .query Scope E A resources) (store : Store) : Except Fault (Except E A × Store) :=
  (flow.run algebra).run store

/-! ## Commands, in three phases around an external call -/

/-- Where a command stopped: finished (with the store after it), or at its external call, with
the continuation the runtime resumes once the call has an outcome. -/
inductive Step (resources : Resources) (Scope E A : Type) : Type 1 where
  | done (result : Except E A) (store : Store)
  | external {C : Type} [ExternalCap C] (request : ExternalCap.Request C)
      (resume : ExternalOutcome C → Flow .command Scope E A resources) (store : Store)

/-- Interpret a command up to its first external call (the free monad is resumable). -/
def advance (store : Store) : Flow .command Scope E A resources → Except Fault (Step resources Scope E A)
  | .pure value => .ok (.done (.ok value) store)
  | .fail err => .ok (.done (.error err) store)
  | .check _ decision err => .ok (.done (match decision with
      | .isTrue proof => .ok ⟨proof⟩
      | .isFalse _ => .error err) store)
  | .request (@RequestF.external _ _ C _ req) => .ok (.external (C := C) req .pure store)
  | .request req =>
    match (request req).run store with
    | .ok (value, after) => .ok (.done (.ok value) after)
    | .error fault => .error fault
  | .bind value next => do
    match ← advance store value with
    | .done (.ok value) after => advance after (next value)
    | .done (.error err) after => .ok (.done (.error err) after)
    | @Step.external _ _ _ _ C _ req resume after =>
      .ok (.external (C := C) req (fun outcome => .bind (resume outcome) next) after)

/-- Did the run between these stores write (rows, identities, notifications or sessions)? -/
def wrote (before after : Store) : Bool :=
  before.storage.rows != after.storage.rows ||
    before.storage.next.map (·.2) != after.storage.next.map (·.2) ||
    before.storage.pendingRevisions != after.storage.pendingRevisions ||
    before.storage.notifications != after.storage.notifications ||
    before.sessions != after.sessions

/-- Run a read-write flow. A domain error discards every write; a fault aborts the run.

A flow that calls `External.run` runs in three phases: its reads up to the call, on the store
as given (a snapshot; a write there is `op.write_before_external`); the call (its mock), after
which `during` stands for the writers that committed meanwhile; then the rest of the flow on
that store, which is where `Clock.now` is read and the writes commit. -/
def command (flow : Flow .command Scope E A resources) (store : Store) (during : Store → Store := id) :
    Except Fault (Except E A × Store) :=
  match advance store flow with
  | .error fault => .error fault
  | .ok (.done result after) =>
    match result with | .ok _ => .ok (result, after) | .error _ => .ok (result, store)
  | .ok (@Step.external _ _ _ _ C _ req resume after) =>
    -- Phase 1 read a snapshot. Its writes would commit before the outcome is known.
    if wrote store after then
      .error (.operation "op.write_before_external" "a write came before the external call")
    else
    -- Phase 2: the call, outside any transaction. Other writers commit meanwhile.
    match (callExternal (C := C) req).run (during after) with
    | .error fault => .error fault
    | .ok (outcome, called) =>
    -- Phase 3: the continuation, under writer admission on the store after the call.
    match advance called (resume outcome) with
    | .error fault => .error fault
    | .ok (.done result final) =>
      match result with | .ok _ => .ok (result, final) | .error _ => .ok (result, called)
    | .ok (@Step.external _ _ _ _ _ _ _ _ _) =>
      .error (.operation "op.multiple_external" "an operation makes at most one external call")

/-! ## Actors -/

/-- The external principal the runtime would build for a gateway-verified user (`none` if the
claims do not describe one). Test harness only: it stands in for the gateway. -/
def externalPrincipal (A : Type) [ExternalPrincipal A] (digest : String) (claims : List (String × String) := []) :
    Option A :=
  ExternalPrincipal.trusted (Trusted.verifiedClaims (Trusted.subject digest) claims)

end LeanApi.Memory
