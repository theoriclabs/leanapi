/- LeanAPI v0.8 core IR (THE-285): Crack A rules (`Rule`, `validate`), typed external work
   (`ExternalCap`, `External.run`) and gateway identity (`Subject`, `ExternalPrincipal`), on
   the golden spec's simulator domain (`tsim-app/spec/{Domain,Api}.lean`), as far as LeanDB
   v0.10 reaches (no `index`, `partition%`, `view%` v2 or `Versioned` yet).
   `SimAppRun.lean` runs it in memory. -/
import LeanDb.Model
import LeanApi.Core
open LeanDb.Model LeanApi.Core

namespace SimApp

/-! ## The ubiquitous language -/

inductive Hardware where
  | H200 | B200 | B300 | GB300
  deriving Domain, BEq

def Hardware.calibrated : Hardware → Bool
  | .H200 | .B200 | .B300 => true
  | .GB300 => false

inductive KernelDsl where
  | cuda | triton | ptx | cute
  deriving Domain, BEq

inductive RunStatus where
  | verified | simOnly | refused | compileFailed
  deriving Domain, BEq

/-- Progress streamed by `SimulateKernel`. -/
inductive SimStage where
  | queued | compiling | executing | profiling
  deriving Domain, BEq

structure ProfilerOutput where
  status : RunStatus
  simulatorSha : String
  cycles : Nat
  deriving Domain, BEq

/-- Every way a simulation can fail. Payload variants get their codec when published. -/
inductive SimError where
  | sourceSize | manifestTooLarge | secretInInput
  | uncalibrated (hardware : Hardware)
  | invalidManifest (detail : String)
  | compileFailed (detail : String) (line : Option Nat)
  | refused (code : String)
  | forbidden | tosRequired | rateLimited
  | timedOut | cancelled | engineUnavailable

/-- The engine's own closed failures, mapped totally into `SimError`. -/
inductive EngineFailure where
  | invalidManifest (detail : String)
  | compileFailed (detail : String) (line : Option Nat)
  | refused (code : String)
  | rateLimited | unavailable

def SimError.ofEngine : EngineFailure → SimError
  | .invalidManifest d => .invalidManifest d
  | .compileFailed d line => .compileFailed d line
  | .refused code => .refused code
  | .rateLimited => .rateLimited
  | .unavailable => .engineUnavailable

/-- Gateway-verified identity. Only the runtime builds one, and `Subject` has no wire codec, so
it can never arrive as request input. -/
structure Viewer where
  private mk ::
  subject : Subject
  allowed : Bool
  emailVerified : Bool
  deriving ExternalPrincipal

/-- A gateway actor with text claims: `email` is required, `nickname` optional. -/
structure Member where
  private mk ::
  subject : Subject
  email : String
  nickname : Option String
  admin : Bool
  deriving ExternalPrincipal

/-- Crack A: a rule names its failure in its type. -/
def Viewer.mayRun (v : Viewer) : Rule SimError (v.allowed = true ∧ v.emailVerified = true) :=
  Rule.check _ .forbidden

def maxSourceBytes : Nat := 64 * 1024
def maxManifestBytes : Nat := 24 * 1024

structure RunDraft where
  hardware : Hardware
  dsl : KernelDsl
  manifest : String
  source : String
  deriving Domain, BEq

namespace RunDraft
def sourceFits (d : RunDraft) :
    Rule SimError (0 < d.source.utf8ByteSize ∧ d.source.utf8ByteSize ≤ maxSourceBytes) :=
  Rule.check _ .sourceSize
def manifestFits (d : RunDraft) : Rule SimError (d.manifest.utf8ByteSize ≤ maxManifestBytes) :=
  Rule.check _ .manifestTooLarge
def calibrated (d : RunDraft) : Rule SimError (d.hardware.calibrated = true) :=
  Rule.check _ (.uncalibrated d.hardware)
def noSecrets (d : RunDraft) :
    Rule SimError ((d.source.contains "tsim_live_" || d.manifest.contains "tsim_live_") = false) :=
  Rule.check _ .secretInInput
/-- The same rules, live in a browser form and enforced by `SimulateKernel`. -/
def problems (d : RunDraft) : List SimError :=
  [d.sourceFits.error?, d.manifestFits.error?, d.calibrated.error?, d.noSecrets.error?].filterMap id
end RunDraft

/-! ## Persistence: rows owned by a `Subject` -/

structure UserRun where
  owner : Subject
  hardware : Hardware
  dsl : KernelDsl
  source : String
  output : ProfilerOutput
  createdAt : Time
  deriving Entity

structure TosAcceptance where
  owner : Subject
  version : String
  acceptedAt : Time
  deriving Entity

constraint TosAcceptance.byOwnerVersion : unique (owner, version)

/-! ## The capability and the commands -/

/-- The only door to the compile/evaluate service. The runtime supplies its implementation. -/
structure SimEngine

instance : ExternalCap SimEngine where
  Request := RunDraft
  Response := ProfilerOutput
  Progress := SimStage
  Failure := EngineFailure
  timeoutMs := 120000

def currentTos : String := "2026-11-29"

structure SimReceipt where
  run : Ref UserRun
  output : ProfilerOutput
  deriving Domain

def AcceptTos (viewer : Viewer) (version : String) : Op SimError Unit := do
  let ⟨_⟩ ← validate viewer.mayRun
  let ⟨_⟩ ← validate (Rule.check (version = currentTos) .tosRequired)
  let now ← Clock.now
  match ← TosAcceptance.insert { owner := viewer.subject, version, acceptedAt := now } with
  | .ok _ | .error .byOwnerVersion => pure ()

/-- Reads, then one external call outside writer admission, then the only write. -/
def SimulateKernel (viewer : Viewer) (draft : RunDraft) : Op SimError SimReceipt := do
  let ⟨_⟩ ← validate viewer.mayRun
  let ⟨_⟩ ← validate draft.sourceFits
  let ⟨_⟩ ← validate draft.manifestFits
  let ⟨_⟩ ← validate draft.calibrated
  let ⟨_⟩ ← validate draft.noSecrets
  let some _ ← TosAcceptance.findBy viewer.subject currentTos | throw .tosRequired
  let output ← match ← External.run SimEngine draft with
    | .ok output => pure output
    | .failed failure => throw (SimError.ofEngine failure)
    | .timedOut => throw .timedOut
    | .cancelled => throw .cancelled
  let now ← Clock.now
  let run ← UserRun.insert
    { owner := viewer.subject, hardware := draft.hardware, dsl := draft.dsl,
      source := draft.source, output, createdAt := now }
  pure { run, output }

/-- `validate` in a `ReadOp`, with an optional external actor: what a draft would be refused for. -/
def CheckDraft (viewer : Option Viewer) (draft : RunDraft) : ReadOp SimError Nat := do
  let some viewer := viewer | throw .forbidden
  let ⟨_⟩ ← validate viewer.mayRun
  let ⟨_⟩ ← ReadOp.validate draft.calibrated
  let ⟨_⟩ ← validate draft.sourceFits
  return draft.source.utf8ByteSize

/-- A gateway actor with text claims; no input at all. -/
def WhoAmI (me : Member) : ReadOp Empty String :=
  pure (me.nickname.getD me.email)

def api : Api := [
  post "/runs"         SimulateKernel,
  post "/tos"          AcceptTos,
  get  "/runs/check"   CheckDraft,
  get  "/me"           WhoAmI
]

/-! ## What publication read off the functions -/

-- The viewer is the actor, never input: only the draft is.
example (input : SimulateKernel.Input) : RunDraft := input.draft
example : SimulateKernel.Actor Unit = Viewer := rfl
example : CheckDraft.Actor Unit = Option Viewer := rfl
example (input : CheckDraft.Input) : RunDraft := input.draft
#guard SimulateKernel.operation.metadata.actor == "Viewer"
example : WhoAmI.Input = Unit := rfl
example : WhoAmI.Actor Unit = Member := rfl

-- `f.uses` and `f.Progress`; the endpoint carries the progress type and its codec.
#guard SimulateKernel.uses == [``SimEngine]
#guard AcceptTos.uses == [] && CheckDraft.uses == []
example : SimulateKernel.Progress = SimStage := rfl
example : AcceptTos.Progress = Unit := rfl
example : api.SimulateKernel.Progress = SimStage := rfl
example : api.AcceptTos.Progress = Unit := rfl
#guard api.SimulateKernel.progressCodec.isSome && api.AcceptTos.progressCodec.isNone
#guard SimulateKernel.operation.metadata.uses == [``SimEngine]
#guard SimulateKernel.operation.metadata.progress == some "SimStage"
#guard AcceptTos.operation.metadata.progress == none
#guard ExternalCap.name SimEngine == ``SimEngine
#guard ExternalCap.timeoutMs SimEngine == 120000

-- The body: five rules (each naming its failure), the snapshot read, the external call, the
-- clock and the write; then the failures thrown from `match` alternatives.
#guard (SimulateKernel.operation.metadata.nodes.map fun n => (n.kind, n.failure)) ==
  [("validate", some "forbidden"), ("validate", some "sourceSize"), ("validate", some "manifestTooLarge"),
   ("validate", some "uncalibrated"), ("validate", some "secretInInput"), ("findBy", none),
   ("external", none), ("now", none), ("insert", none),
   ("throw", some "timedOut"), ("throw", some "cancelled"), ("throw", some "tosRequired")]
#guard (SimulateKernel.operation.metadata.nodes.filterMap (·.capability)) == [``SimEngine]
#guard SimulateKernel.operation.metadata.writeEntities == ["SimApp.UserRun"]
#guard (CheckDraft.operation.metadata.nodes.map fun n => (n.kind, n.failure)) ==
  [("validate", none), ("validate", some "uncalibrated"), ("validate", some "sourceSize"), ("throw", some "forbidden")]
#guard (AcceptTos.operation.metadata.nodes.map fun n => (n.kind, n.failure)) ==
  [("validate", some "forbidden"), ("validate", some "tosRequired"), ("now", none), ("insert", none)]
#guard api.CheckDraft.kind == .query

/-! ## `Subject`: stored and compared, never sent -/

open Lean Meta in
run_meta do
  let subject := mkConst ``Subject
  for cls in [``Ontology.Wire, ``QueryParam, ``PathParam] do
    if (← synthInstance? (mkApp (mkConst cls) subject)).isSome then
      throwError "Subject must not have a {cls} instance"
  unless (← resolvePathParam? subject).isNone && (← resolveQueryParam? subject).isNone do
    throwError "Subject must not have a URL codec"
  for cls in [``StorageCodec, ``SqlScalar, ``FieldType] do
    unless (← synthInstance? (mkApp (mkConst cls) subject)).isSome do
      throwError "Subject needs a {cls} instance to be a column"
#guard Trusted.subject "a" == Trusted.subject "a" && !decide (Trusted.subject "a" = Trusted.subject "b")
-- The storage codec round-trips.
#guard ((StorageCodec.codec (α := Subject)).decode ((StorageCodec.codec (α := Subject)).encode (Trusted.subject "d"))).toOption == some (Trusted.subject "d")

/-! ## Rules as plain values -/

private def draft (source : String) (hardware : Hardware := .H200) (manifest : String := "{}") : RunDraft :=
  { hardware, dsl := .cuda, manifest, source }

#guard (draft "x").problems.isEmpty
#guard ((draft "").problems.map SimError.ctorIdx) == [SimError.sourceSize.ctorIdx]
#guard ((draft "tsim_live_key" .GB300).problems.map SimError.ctorIdx) ==
  [(SimError.uncalibrated .GB300).ctorIdx, SimError.secretInInput.ctorIdx]
#guard (Rule.check (1 < 2) "never" : Rule String (1 < 2)).error? == none
#guard (Rule.check (2 < 1) "two is not below one" : Rule String (2 < 1)).error? == some "two is not below one"
#guard match (Rule.check (3 = 3) () : Rule Unit (3 = 3)) with
  | .ok ⟨_⟩ => true
  | .error _ => false

end SimApp
