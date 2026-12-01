/- LeanAPI v0.8 view publication (THE-286, LAPI-3): the golden spec's read models
   (`tsim-app/spec/{Domain,Schema,Views}.lean`), trimmed to what publication reaches, on LeanDB
   v0.11: `partition%` (a `.readOnly` evidence partition), `index`, `view%` v2 (joins, renamed
   fields, `derived`, static `where`, `principal`, `.byKey`/`.byId`, `count`) and a `deriving
   Versioned` column. The published surface is `GoldenApi.lean`; the compile-time rejections
   in `fixtures/core/` import this module, which publishes nothing. -/
import LeanDb.Model
import LeanApi.Core
open LeanDb.Model LeanApi.Core

namespace GoldenViews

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

inductive KernelFamily where
  | rmsnorm | layernorm | gemm | attention
  deriving Domain, BEq

inductive RunStatus where
  | verified | simOnly | refused | compileFailed
  deriving Domain, BEq

/-- Progress streamed by `SimulateKernel`. -/
inductive SimStage where
  | queued | compiling | executing | profiling
  deriving Domain, BEq

/-- Frozen v1 shape. Never edit a published version; add the next one. -/
structure ProfilerOutputV1 where
  status : String
  cycles : Nat
  deriving Domain, BEq

structure ProfilerOutput where
  status : RunStatus
  simulatorSha : String
  cycles : Nat
  deriving Domain, BEq

/-- Crack B: every persisted simulator output stays decodable forever. -/
inductive StoredProfilerOutput where
  | v1 (output : ProfilerOutputV1)
  | v2 (output : ProfilerOutput)
  deriving Versioned

def StoredProfilerOutput.latest : StoredProfilerOutput → ProfilerOutput
  | .v1 o => { status := if o.status == "verified" then .verified else .simOnly,
               simulatorSha := "", cycles := o.cycles }
  | .v2 o => o

/-- Every way a simulation can fail. It is published from another module (`GoldenApi.lean`),
where LeanDB derives no codec for an imported type, so it derives its own here. -/
inductive SimError where
  | forbidden | tosRequired | rateLimited
  | timedOut | cancelled | engineUnavailable
  deriving Domain

inductive EngineFailure where
  | rateLimited | unavailable

def SimError.ofEngine : EngineFailure → SimError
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

/-- Signed simulator error against silicon, in percent with two decimals (`-4.30`). -/
def pctError (actual simulated : Option (ScaledInt 3)) : Option (ScaledInt 2) := do
  let bps ← (← simulated).basisPoints (← actual)
  (ScaledInt.ofRaw bps).toOption

/-! ## Persistence: seeded evidence (read-only when published) and user data -/

partition% Benchmarks as "benchmarks" (published := .readOnly)
partition% AppData as "app"

namespace Benchmarks
structure Kernel where
  slug : String
  title : String
  dsl : KernelDsl
  family : KernelFamily
  sourceUrl : String
  sourceCode : String
  publishOnWeb : Bool
  playgroundEnabled : Bool
  deriving Entity
constraint Kernel.bySlug : unique slug
index Kernel.byPublished : (publishOnWeb, slug)
index Kernel.byFamily : (publishOnWeb, family, slug)

structure BenchmarkCampaign where
  campaignKey : String
  hardware : Hardware
  simulatorSha : String
  reproCommand : Option String
  deriving Entity
constraint BenchmarkCampaign.byKey : unique campaignKey

structure KernelRun where
  runKey : String
  kernel : Ref Kernel
  campaign : Ref BenchmarkCampaign
  hardware : Hardware
  shapeLabel : String
  actualNs : Option (ScaledInt 3)
  simulatedNs : Option (ScaledInt 3)
  /-- Sort key only. Displays use the derived, never-stale `errorPct`. -/
  absErrorBps : Option (ScaledInt 2)
  status : RunStatus
  publishOnWeb : Bool
  isLatest : Bool
  deriving Entity
constraint KernelRun.byKey : unique runKey
index KernelRun.byError : (hardware, publishOnWeb, isLatest, status, absErrorBps)
index KernelRun.byActual : (hardware, publishOnWeb, isLatest, status, actualNs)
index KernelRun.bySimulated : (hardware, publishOnWeb, isLatest, status, simulatedNs)
index KernelRun.byKernel : (kernel, publishOnWeb, isLatest, hardware)
end Benchmarks

namespace AppData
structure UserRun where
  owner : Subject
  hardware : Hardware
  dsl : KernelDsl
  source : String
  output : StoredProfilerOutput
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

/-! ## Read models (`spec/Views.lean`) -/

view% VerifiedBenchmarks from KernelRun where
  join := [k : Kernel on kernel]
  fields := [id, hardware, shapeLabel, actualNs, simulatedNs,
             slug := k.slug, title := k.title, family := k.family]
  derived := [errorPct := pctError actualNs simulatedNs]
  where := [publishOnWeb == true, isLatest == true, status == .verified]
  filterBy := [hardware : Hardware]
  orderBy := [absErrorBps, actualNs, simulatedNs]
  defaultOrder := .asc .absErrorBps
  page := .cursor (defaultLimit := 40, maxLimit := 100, count := true)
  requireIndex := true

view% KernelCatalog from Kernel where
  fields := [slug, title, family, dsl, playgroundEnabled]
  where := [publishOnWeb == true]
  filterBy := [family : Option KernelFamily]
  orderBy := [slug]
  defaultOrder := .asc .slug
  page := .cursor (defaultLimit := 40, maxLimit := 100)
  requireIndex := true

view% KernelDetail from KernelRun where
  join := [k : Kernel on kernel, c : BenchmarkCampaign on campaign]
  fields := [runKey, hardware, shapeLabel, actualNs, simulatedNs, status,
             title := k.title, sourceUrl := k.sourceUrl,
             simulatorSha := c.simulatorSha, reproCommand := c.reproCommand]
  derived := [errorPct := pctError actualNs simulatedNs]
  where := [publishOnWeb == true, isLatest == true]
  filterBy := [kernel : Ref Kernel]
  orderBy := [hardware]
  defaultOrder := .asc .hardware
  page := .cursor (defaultLimit := 12, maxLimit := 48)
  requireIndex := true

/-- Published kernel source is public, so anonymous visitors can browse the playground. -/
view% PlaygroundSeed from Kernel where
  fields := [slug, title, dsl, sourceCode]
  where := [publishOnWeb == true, playgroundEnabled == true]
  page := .byKey bySlug

/-- Principal-scoped: another owner's row reads as `none`, exactly like a missing row. -/
view% SavedUserRun from UserRun where
  fields := [id, hardware, dsl, source, output, createdAt]
  principal := owner
  page := .byId

/-! ## The capability and the commands (`spec/Api.lean`) -/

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
  let ⟨_⟩ ← validate (Rule.check (draft.hardware.calibrated = true) .forbidden)
  let some _ ← TosAcceptance.byOwnerVersion.find viewer.subject currentTos | throw .tosRequired
  let output ← match ← External.run SimEngine draft with
    | .ok output => pure output
    | .failed failure => throw (SimError.ofEngine failure)
    | .timedOut => throw .timedOut
    | .cancelled => throw .cancelled
  let now ← Clock.now
  let run ← UserRun.insert
    { owner := viewer.subject, hardware := draft.hardware, dsl := draft.dsl, source := draft.source,
      output := .store output, createdAt := now }
  pure { run, output }

/-! ## The seeder: the only writer of `Benchmarks.*` (never published) -/

/-- A duplicate key while seeding. -/
inductive SeedError where
  | duplicate
  deriving Domain

/-- Nanoseconds with three decimals: `ns 9570` is `9.570`. -/
def ns (raw : Int) : Option (ScaledInt 3) := (ScaledInt.ofRaw raw).toOption
def bps (raw : Int) : Option (ScaledInt 2) := (ScaledInt.ofRaw raw).toOption

structure Seeded where
  rmsnorm : Ref Kernel
  gemm : Ref Kernel
  hidden : Ref Kernel
  deriving Domain

/-- Two published kernels (one playground-enabled), one unpublished; verified, simulator-only,
superseded and unpublished runs, so `where` has something to hide. -/
def seedEvidence : Op SeedError Seeded := do
  let kernel := fun (slug title : String) (family : KernelFamily) (publishOnWeb playgroundEnabled : Bool) =>
    ({ slug, title, dsl := .cuda, family, sourceUrl := s!"https://example.org/{slug}",
       sourceCode := s!"// {slug}", publishOnWeb, playgroundEnabled } : Kernel)
  let .ok rmsnorm ← Kernel.insert (kernel "rmsnorm-a" "RMSNorm A" .rmsnorm true true) | throw .duplicate
  let .ok gemm ← Kernel.insert (kernel "gemm-b" "GEMM B" .gemm true false) | throw .duplicate
  let .ok hidden ← Kernel.insert (kernel "hidden-c" "Hidden C" .attention false true) | throw .duplicate
  let .ok campaign ← BenchmarkCampaign.insert
      { campaignKey := "h200-2026-11", hardware := .H200, simulatorSha := "abc123",
        reproCommand := some "tsim run --campaign h200-2026-11" } | throw .duplicate
  let run := fun (runKey : String) (kernel : Ref Kernel) (hardware : Hardware) (actual simulated : Int)
      (absError : Int) (status : RunStatus) (publishOnWeb isLatest : Bool) =>
    ({ runKey, kernel, campaign, hardware, shapeLabel := "4096x4096", actualNs := ns actual,
       simulatedNs := ns simulated, absErrorBps := bps absError, status, publishOnWeb,
       isLatest } : KernelRun)
  let runs := [
    run "r1" rmsnorm .H200 10000 9570 430 .verified true true,     -- errorPct -4.30
    run "r2" gemm .H200 20000 21000 500 .verified true true,       -- errorPct 5.00
    run "r3" rmsnorm .B200 12000 12120 100 .verified true true,    -- another hardware
    run "r4" gemm .H200 20000 26000 3000 .simOnly true true,       -- not verified
    run "r5" rmsnorm .H200 10000 15000 5000 .verified true false,  -- superseded
    run "r6" hidden .H200 10000 10100 100 .verified false true]    -- unpublished
  for row in runs do
    let .ok _ ← KernelRun.insert row | throw .duplicate
  return { rmsnorm, gemm, hidden }

end GoldenViews
