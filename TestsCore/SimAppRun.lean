/- The simulator domain (`SimApp.lean`) on Memory: rules with their own failures, gateway
   actors built from verified claims, and the one external call answered by a typed mock in
   all four outcomes, in three phases (snapshot reads, the call, the writes). -/
import TestsCore.SimApp
open LeanDb.Model LeanApi.Core Ontology SimApp

namespace SimAppRun

private def check (label : String) (condition : Bool) : IO Unit :=
  unless condition do throw (IO.userError ("FAIL: " ++ label))
private def ok [Repr E] (value : Except E A) : IO A :=
  match value with | .ok value => pure value | .error error => throw (IO.userError (reprStr error))
private def parsed (value : Validation A) : IO A :=
  match value with | .ok value => pure value | .error _ => throw (IO.userError "fixture value rejected")
private def run (op : Op ε α) (store : LeanApi.Memory.Store) (during : LeanApi.Memory.Store → LeanApi.Memory.Store := id) :
    IO (Except ε α × LeanApi.Memory.Store) :=
  ok (LeanApi.Memory.command (op : Flow .command OpScope ε α) store during)
private def read (op : ReadOp ε α) (store : LeanApi.Memory.Store) : IO (Except ε α) := do
  let (result, _) ← ok (LeanApi.Memory.read (op : Flow .query OpScope ε α) store)
  return result
private def rows (store : LeanApi.Memory.Store) (entity : String) : Nat :=
  LeanApi.Memory.rowCount store ("SimApp." ++ entity)

deriving instance Repr for Hardware
deriving instance Repr for RunStatus
deriving instance Repr for SimError
deriving instance Repr for ProfilerOutput
instance : Repr SimReceipt := ⟨fun receipt _ => s!"run {receipt.run.key}"⟩

private def code : SimError → String
  | .sourceSize => "sourceSize" | .manifestTooLarge => "manifestTooLarge" | .secretInInput => "secretInInput"
  | .uncalibrated _ => "uncalibrated" | .invalidManifest _ => "invalidManifest"
  | .compileFailed d line => s!"compileFailed {d} {line}" | .refused c => s!"refused {c}"
  | .forbidden => "forbidden" | .tosRequired => "tosRequired" | .rateLimited => "rateLimited"
  | .timedOut => "timedOut" | .cancelled => "cancelled" | .engineUnavailable => "engineUnavailable"
private def failsWith (result : Except SimError α) (expected : String) : Bool :=
  match result with | .error error => code error == expected | .ok _ => false

/-- The engine, mocked by what the source asks for. -/
private def engine (draft : RunDraft) : ExternalOutcome SimEngine :=
  match draft.source with
  | "timeout" => .timedOut
  | "cancel" => .cancelled
  | "broken" => .failed (.compileFailed "expected ';'" (some 3))
  | "busy" => .failed .rateLimited
  | source => .ok { status := .verified, simulatorSha := "abc123", cycles := source.length }

private def draft (source : String) (hardware : Hardware := .H200) : RunDraft :=
  { hardware, dsl := .cuda, manifest := "{}", source }

private def viewer (digest : String) (claims : List (String × String) := [("allowed", "true"), ("emailVerified", "true")]) :
    IO Viewer :=
  match LeanApi.Memory.externalPrincipal Viewer digest claims with
  | some viewer => pure viewer
  | none => throw (IO.userError "claims refused")

/-- Revoke a viewer's acceptance (a concurrent writer, in `during`). -/
private def revoke (subject : Subject) : Op Empty Unit := do
  match ← TosAcceptance.findBy subject currentTos with
  | some row => TosAcceptance.delete row
  | none => pure ()

/-- Two external calls: the runtime refuses the second (publication refuses the operation). -/
private def twice (draft : RunDraft) : Op SimError Unit := do
  let _ ← External.run SimEngine draft
  let _ ← External.run SimEngine draft
  pure ()

/-- A write before the external call: the runtime refuses it (publication too). -/
private def writeFirst (viewer : Viewer) (draft : RunDraft) : Op SimError Unit := do
  let _ ← TosAcceptance.insert { owner := viewer.subject, version := "early", acceptedAt := ← Clock.now }
  let _ ← External.run SimEngine draft
  pure ()

private def clock (seconds : Int) : IO Instant := parsed (Instant.ofEpochSeconds seconds)

def principals : IO Unit := do
  -- Claims bind fields by name; an absent flag is `false`; a malformed one builds no actor.
  let asha ← viewer "asha"
  check "subject from the verified claims" (ExternalPrincipal.subject asha == Trusted.subject "asha")
  check "flags from claims" (asha.allowed && asha.emailVerified)
  let some unverified := LeanApi.Memory.externalPrincipal Viewer "ben" [("allowed", "true")]
    | throw (IO.userError "FAIL: an absent flag should read as false")
  check "absent flag is false" (unverified.allowed && !unverified.emailVerified)
  check "malformed flag builds no actor"
    (LeanApi.Memory.externalPrincipal Viewer "eve" [("allowed", "yes")]).isNone
  check "rules read the actor" (asha.mayRun.error?.isNone && failsWith (unverified.mayRun.map (fun _ => ())) "forbidden")
  -- Text claims: a `String` field is required, an `Option String` field optional.
  let store : LeanApi.Memory.Store := { now := ← clock 1000 }
  let some member := LeanApi.Memory.externalPrincipal Member "m1" [("email", "m@example.org"), ("admin", "true")]
    | throw (IO.userError "FAIL: a member with an email claim was refused")
  check "required and optional text claims" (member.email == "m@example.org" && member.nickname.isNone && member.admin)
  check "a missing required claim builds no actor"
    (LeanApi.Memory.externalPrincipal Member "m2" [("nickname", "em")]).isNone
  let some nick := LeanApi.Memory.externalPrincipal Member "m3" [("email", "n@example.org"), ("nickname", "en")]
    | throw (IO.userError "FAIL: a member with a nickname was refused")
  check "a published ReadOp takes the gateway actor"
    ((match ← read (WhoAmI nick) store with | .ok name => name == "en" | .error e => nomatch e) &&
     (match ← read (WhoAmI member) store with | .ok name => name == "m@example.org" | .error e => nomatch e))
  IO.println "PASS external principals: subject and claims by name, absent flag false, missing or malformed claims refused"

def rules : IO Unit := do
  let store : LeanApi.Memory.Store := { now := ← clock 1000 }
  let asha ← viewer "asha"
  -- `validate` in a `ReadOp`, with an optional gateway actor.
  check "ReadOp validate passes" (match ← read (CheckDraft (some asha) (draft "abcd")) store with
    | .ok size => size == 4 | .error _ => false)
  check "ReadOp validate fails with the rule's own error" (failsWith (← read (CheckDraft (some asha) (draft "x" .GB300)) store) "uncalibrated")
  check "rules run in order" (failsWith (← read (CheckDraft (some asha) (draft "" .GB300)) store) "uncalibrated")
  check "anonymous refused" (failsWith (← read (CheckDraft none (draft "x")) store) "forbidden")
  -- Rules hold before any write: a refused acceptance writes nothing.
  let (wrong, after) ← run (AcceptTos asha "2020-01-01") store
  check "wrong ToS version → tosRequired, nothing written" (failsWith wrong "tosRequired" && rows after "TosAcceptance" == 0)
  IO.println "PASS rules: Rule.check/error?, validate in Op and ReadOp, failures named by the rule"

def external : IO Unit := do
  let mocks := [LeanApi.Memory.ExternalMock.of SimEngine engine]
  let initial : LeanApi.Memory.Store := { now := ← clock 1000, externals := mocks }
  let asha ← viewer "asha"
  -- Before the terms are accepted, no external call is made.
  let (early, store) ← run (SimulateKernel asha (draft "kernel")) initial
  check "ToS first → tosRequired, engine not called" (failsWith early "tosRequired" && store.externalCalls.isEmpty)
  -- Rules fail before the call too.
  let (refused, _) ← run (SimulateKernel asha (draft "tsim_live_secret")) initial
  check "secret in input → secretInInput, engine not called" (failsWith refused "secretInInput")
  let (_, store) ← run (AcceptTos asha currentTos) store
  let (again, store) ← run (AcceptTos asha currentTos) store
  check "accepting twice is idempotent" ((match again with | .ok () => true | .error _ => false) && rows store "TosAcceptance" == 1)
  -- .ok: the receipt, and the one write after the call.
  let (receipt, store) ← run (SimulateKernel asha (draft "kernel")) store
  let receipt ← ok receipt
  check ".ok → the engine's output, persisted" (receipt.output.cycles == 6 && rows store "UserRun" == 1)
  check "one call, to SimEngine" (store.externalCalls == [``SimEngine])
  -- .failed, .timedOut, .cancelled: the operation's own errors; nothing is written.
  for (source, expected) in [("broken", "compileFailed expected ';' (some 3)"), ("busy", "rateLimited"),
      ("timeout", "timedOut"), ("cancel", "cancelled")] do
    let (result, after) ← run (SimulateKernel asha (draft source)) store
    check s!"{source} → {expected}, no run written" (failsWith result expected && rows after "UserRun" == 1)
    check s!"{source}: the call was made" (after.externalCalls.length == 2)
  -- Unmocked capability: a fault, not an outcome.
  match LeanApi.Memory.command (SimulateKernel asha (draft "kernel") : Flow .command OpScope SimError SimReceipt)
      { store with externals := [] } with
  | .error fault => check "no mock → external.unavailable" (fault.code == "external.unavailable")
  | .ok _ => throw (IO.userError "FAIL: an unmocked capability answered")
  IO.println "PASS external work: .ok / .failed / .timedOut / .cancelled through a typed mock, no write unless .ok"

def phases : IO Unit := do
  let mocks := [LeanApi.Memory.ExternalMock.of SimEngine engine]
  let initial : LeanApi.Memory.Store := { now := ← clock 1000, externals := mocks }
  let asha ← viewer "asha"
  let ben ← viewer "ben"
  let (_, store) ← run (AcceptTos asha currentTos) initial
  let (_, store) ← run (AcceptTos ben currentTos) store
  let later ← clock 5000
  -- While the call runs, another writer revokes Asha's acceptance and records Ben's run; the
  -- clock moves on. The ToS read came from the snapshot before the call; the write lands on
  -- the store after it, with the clock sampled then.
  let during := fun (live : LeanApi.Memory.Store) =>
    match LeanApi.Memory.command (revoke asha.subject : Flow .command OpScope Empty Unit) live with
    | .ok (_, revoked) => { revoked with now := later }
    | .error _ => live
  let (receipt, after) ← run (SimulateKernel asha (draft "kernel")) store during
  let receipt ← ok receipt
  check "phase 1: the snapshot read passed" (rows after "UserRun" == 1)
  check "phase 2: the concurrent revoke committed" (rows after "TosAcceptance" == 1)
  let row ← ok ((LeanApi.Memory.lookup (Scope := OpScope) receipt.run).run after |>.map (·.1))
  let some row := row | throw (IO.userError "FAIL: the run row is missing")
  check "phase 3: Clock.now sampled after the call" (row.value.createdAt == later && row.value.owner == asha.subject)
  -- The runtime guards what publication rejects.
  match LeanApi.Memory.command (writeFirst asha (draft "kernel") : Flow .command OpScope SimError Unit) store with
  | .error fault => check "write before the call → op.write_before_external" (fault.code == "op.write_before_external")
  | .ok _ => throw (IO.userError "FAIL: a write before the external call was committed")
  match LeanApi.Memory.command (twice (draft "kernel") : Flow .command OpScope SimError Unit) store with
  | .error fault => check "second call → op.multiple_external" (fault.code == "op.multiple_external")
  | .ok _ => throw (IO.userError "FAIL: a second external call was made")
  IO.println "PASS three phases: snapshot reads, the call outside the transaction, writes after it (Clock.now sampled there)"

def main : IO Unit := do
  principals
  rules
  external
  phases

end SimAppRun
