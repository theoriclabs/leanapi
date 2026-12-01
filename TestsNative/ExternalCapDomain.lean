/- The domain of the external-work checks (THE-288, LAPI-5), in its own module, as the golden
   spec splits `spec/Domain.lean`, `spec/Schema.lean` and `spec/Views.lean` from `spec/Api.lean`:
   closed failures with payload variants and no `deriving` (`SimError`, `EngineFailure`; their
   codec is derived where they are published, `ExternalCapApi.lean`), a gateway principal
   (`Viewer`), a read-only evidence partition and a writable one, two views, and one external
   capability (`SimEngine`). Nothing here is published.

   The operations that write (`AcceptTos`, `SimulateKernel`) are declared here, next to the
   entities: LeanDB realizes an entity's generated operations (`UserRun.insert`, …) only in the
   module that declares the entity. They are published from `ExternalCapApi.lean`. -/
import LeanDb.Model
import LeanApi.Core

namespace ExtLab
open LeanDb.Model LeanApi.Core

/-! ## The ubiquitous language -/

inductive Hardware where
  | H200 | B200 | GB300
  deriving Domain, BEq

def Hardware.calibrated : Hardware → Bool
  | .H200 | .B200 => true
  | .GB300 => false

inductive KernelDsl where
  | cuda | triton
  deriving Domain, BEq

/-- Progress streamed while the engine works. -/
inductive SimStage where
  | queued | compiling | executing | profiling
  deriving Domain, BEq

inductive RunStatus where
  | verified | simOnly
  deriving Domain, BEq

structure ProfilerOutput where
  status : RunStatus
  simulatorSha : String
  cycles : Nat
  deriving Domain, BEq

/-- Every way a simulation can fail. Payload variants cannot carry `deriving Domain` (golden
spec, trade-off 5): the codec is derived when publication reaches it, in another module. -/
inductive SimError where
  | sourceSize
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
  | .invalidManifest detail => .invalidManifest detail
  | .compileFailed detail line => .compileFailed detail line
  | .refused code => .refused code
  | .rateLimited => .rateLimited
  | .unavailable => .engineUnavailable

/-- Gateway-verified identity: only the runtime builds one. -/
structure Viewer where
  private mk ::
  subject : Subject
  allowed : Bool
  emailVerified : Bool
  deriving ExternalPrincipal

def Viewer.mayRun (v : Viewer) : Rule SimError (v.allowed = true ∧ v.emailVerified = true) :=
  Rule.check _ .forbidden

structure RunDraft where
  hardware : Hardware
  dsl : KernelDsl
  source : String
  deriving Domain, BEq

namespace RunDraft
def sourceFits (d : RunDraft) : Rule SimError (0 < d.source.length ∧ d.source.length ≤ 4096) :=
  Rule.check _ .sourceSize
def calibrated (d : RunDraft) : Rule SimError (d.hardware.calibrated = true) :=
  Rule.check _ (.uncalibrated d.hardware)
end RunDraft

/-! ## Persistence: seeded evidence (read-only when published) and user data -/

partition% Benchmarks as "lapi5_benchmarks" (published := .readOnly)
partition% AppData as "lapi5_app"

namespace Benchmarks
structure Kernel where
  slug : String
  title : String
  dsl : KernelDsl
  publishOnWeb : Bool
  deriving Entity
constraint Kernel.bySlug : unique slug
index Kernel.byPublished : (publishOnWeb, slug)
end Benchmarks

namespace AppData
structure UserRun where
  owner : Subject
  hardware : Hardware
  source : String
  output : ProfilerOutput
  createdAt : Time
  deriving Entity
index UserRun.byOwner : (owner, createdAt)

structure TosAcceptance where
  owner : Subject
  version : String
  acceptedAt : Time
  deriving Entity
constraint TosAcceptance.byOwnerVersion : unique (owner, version)
end AppData

open Benchmarks AppData

/-! ## Read models -/

view% KernelCatalog from Kernel where
  fields := [slug, title, dsl]
  where := [publishOnWeb == true]
  orderBy := [slug]
  defaultOrder := .asc .slug
  page := .cursor (defaultLimit := 20, maxLimit := 50)
  requireIndex := true

/-- Principal-scoped: another owner's run reads as `none`. -/
view% SavedUserRun from UserRun where
  fields := [id, hardware, source, output, createdAt]
  principal := owner
  page := .byId

/-! ## The external capability and the commands -/

/-- The only door to the simulation service. The implementation is supplied by the runtime
(`ExternalImpl`), never here. A short timeout keeps the timeout check fast. -/
structure SimEngine

instance : ExternalCap SimEngine where
  Request := RunDraft
  Response := ProfilerOutput
  Progress := SimStage
  Failure := EngineFailure
  timeoutMs := 1500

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
  let ⟨_⟩ ← validate draft.calibrated
  let some _ ← TosAcceptance.byOwnerVersion.find viewer.subject currentTos | throw .tosRequired
  let output ← match ← External.run SimEngine draft with
    | .ok output => pure output
    | .failed failure => throw (SimError.ofEngine failure)
    | .timedOut => throw .timedOut
    | .cancelled => throw .cancelled
  let now ← Clock.now
  let run ← UserRun.insert
    { owner := viewer.subject, hardware := draft.hardware, source := draft.source, output, createdAt := now }
  pure { run, output }

/-- The seeder: the only writer of `Benchmarks.*` (never published). -/
def seedKernels : DB Nat := do
  let .ok _ ← Kernel.insert { slug := "gemm", title := "FP8 GEMM", dsl := .cuda, publishOnWeb := true }
    | return 0
  let .ok _ ← Kernel.insert { slug := "rmsnorm", title := "RMSNorm", dsl := .triton, publishOnWeb := true }
    | return 0
  let .ok _ ← Kernel.insert { slug := "draft", title := "Unpublished", dsl := .cuda, publishOnWeb := false }
    | return 0
  return 3

derive_requirements seedKernels

end ExtLab
