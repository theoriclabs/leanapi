/- The published views of `GoldenApi.lean` on Memory, through the endpoints' own operations:
   static `where` hides unverified, superseded and unpublished rows; joins and `derived` fill the
   row; filters, order, keyset cursors and `count`; `.byKey` behind `where`; and owner isolation
   of the principal-scoped `.byId` view, its owner bound from the gateway actor's subject. -/
import TestsCore.GoldenApi
open LeanDb.Model LeanApi.Core Ontology GoldenViews GoldenViews.Benchmarks GoldenViews.AppData

namespace GoldenApiRun

private def check (label : String) (condition : Bool) : IO Unit :=
  unless condition do throw (IO.userError ("FAIL: " ++ label))
private def parsed (value : Validation A) : IO A :=
  match value with | .ok value => pure value | .error _ => throw (IO.userError "fixture value rejected")

/-- Run a published read (its operation, as the endpoint carries it) against `store`. -/
private def readView (operation : Operation .query Actor I O Empty) (actor : Actor OpScope) (input : I)
    (store : LeanApi.Memory.Store) : IO O := do
  match LeanApi.Memory.read (operation.body actor input) store with
  | .ok (.ok output, _) => pure output
  | .ok (.error error, _) => nomatch error
  | .error fault => throw (IO.userError s!"FAIL: storage fault {fault.code}")

private def command (op : Op ε α) (store : LeanApi.Memory.Store) : IO (Except ε α × LeanApi.Memory.Store) :=
  match LeanApi.Memory.command (op : Flow .command OpScope ε α) store with
  | .ok result => pure result
  | .error fault => throw (IO.userError s!"FAIL: fault {fault.code}")

private def viewer (digest : String) : IO Viewer :=
  match LeanApi.Memory.externalPrincipal Viewer digest [("allowed", "true"), ("emailVerified", "true")] with
  | some viewer => pure viewer
  | none => throw (IO.userError "claims refused")

private def engine (draft : RunDraft) : ExternalOutcome SimEngine :=
  .ok { status := .verified, simulatorSha := "abc123", cycles := draft.source.length }

private def raw (value : Option (ScaledInt d)) : Option Int := value.map (·.raw)

/-- The evidence the seeder wrote, and a store with a clock and the engine's mock. -/
def seeded : IO (Seeded × LeanApi.Memory.Store) := do
  let initial : LeanApi.Memory.Store :=
    { now := ← parsed (Instant.ofEpochSeconds 1000), externals := [LeanApi.Memory.ExternalMock.of SimEngine engine] }
  let (result, store) ← command seedEvidence initial
  match result with
  | .ok seeded => pure (seeded, store)
  | .error _ => throw (IO.userError "FAIL: seeding")

def views : IO Unit := do
  let (kernels, store) ← seeded
  -- `.cursor` with a join, `derived` and a static `where`: only verified, latest, published runs.
  let page ← readView api.VerifiedBenchmarks.operation () { hardware := .H200 } store
  check "where hides simOnly, superseded and unpublished runs" (page.rows.size == 2)
  check "default order: absErrorBps ascending" (page.rows.map (·.slug) == #["rmsnorm-a", "gemm-b"])
  check "joined fields, renamed" (page.rows.map (·.title) == #["RMSNorm A", "GEMM B"])
  check "derived errorPct from the read set" (page.rows.map (raw ·.errorPct) == #[some (-430), some 500])
  check "count := true fills totalCount" (page.totalCount == some 2)
  -- Keyset pages: limit, then the cursor resumes.
  let first ← readView api.VerifiedBenchmarks.operation () { hardware := .H200, limit := 1 } store
  let some cursor := first.nextCursor | throw (IO.userError "FAIL: no cursor after a full page")
  let next ← readView api.VerifiedBenchmarks.operation () { hardware := .H200, limit := 1, cursor := some cursor } store
  check "cursor resumes after the last row" (first.rows.map (·.slug) == #["rmsnorm-a"] && next.rows.map (·.slug) == #["gemm-b"])
  let byActual ← readView api.VerifiedBenchmarks.operation () { hardware := .H200, order := .actualNs, dir := .desc } store
  check "a declared order column and direction" (byActual.rows.map (·.slug) == #["gemm-b", "rmsnorm-a"])
  let b200 ← readView api.VerifiedBenchmarks.operation () { hardware := .B200 } store
  check "the hardware filter" (b200.rows.map (raw ·.errorPct) == #[some 100])
  -- An optional filter: absent reads every published kernel.
  let catalog ← readView api.KernelCatalog.operation () {} store
  check "catalog: published kernels only, by slug" (catalog.rows.map (·.slug) == #["gemm-b", "rmsnorm-a"])
  let gemms ← readView api.KernelCatalog.operation () { family := some .gemm } store
  check "catalog: family filter" (gemms.rows.map (·.slug) == #["gemm-b"])
  -- Two joins: the kernel and its campaign.
  let detail ← readView api.KernelDetail.endpoint.operation () { kernel := kernels.rmsnorm } store
  check "detail: two joins" (detail.rows.size == 2 && detail.rows.all (·.simulatorSha == "abc123") &&
    detail.rows.all (·.reproCommand == some "tsim run --campaign h200-2026-11") && detail.rows.all (·.title == "RMSNorm A"))
  let hidden ← readView api.KernelDetail.endpoint.operation () { kernel := kernels.hidden } store
  check "detail: an unpublished kernel's runs are hidden" hidden.rows.isEmpty
  -- `.byKey` behind `where`: a hidden row reads as `none`, like a missing one.
  let seed ← readView api.PlaygroundSeed.endpoint.operation () { slug := "rmsnorm-a" } store
  check "seed: a playground kernel" ((seed.map (·.sourceCode)) == some "// rmsnorm-a")
  for slug in ["gemm-b", "hidden-c", "missing"] do
    check s!"seed: {slug} reads as none" (← readView api.PlaygroundSeed.endpoint.operation () { slug } store).isNone
  IO.println "PASS published views: where, joins, derived, order, cursor, count, optional filter, .byKey"

def owners : IO Unit := do
  let (_, store) ← seeded
  let asha ← viewer "asha"
  let ben ← viewer "ben"
  let (_, store) ← command (AcceptTos asha currentTos) store
  let (receipt, store) ← command (SimulateKernel asha { hardware := .H200, dsl := .cuda, source := "kernel" }) store
  let receipt ← match receipt with
    | .ok receipt => pure receipt
    | .error _ => throw (IO.userError "FAIL: SimulateKernel")
  -- The owner argument is the caller's subject: the owner reads the run, anyone else `none`.
  let mine ← readView api.SavedUserRun.endpoint.operation asha { id := receipt.run } store
  check "owner reads their run" ((mine.map (·.source)) == some "kernel")
  check "the stored output reads through latest" ((mine.map (·.output.latest.cycles)) == some 6)
  let theirs ← readView api.SavedUserRun.endpoint.operation ben { id := receipt.run } store
  check "another owner's run reads as none" theirs.isNone
  let missing ← parsed (Ref.parse (T := UserRun) "999")
  check "a missing run reads as none" (← readView api.SavedUserRun.endpoint.operation asha { id := missing } store).isNone
  IO.println "PASS owner-only view: the owner argument is the gateway subject; another owner's row is none"

def urlCodecs : IO Unit := do
  -- `PageCursor` tokens are `v2.`; closed enums by their wire names.
  let (_, store) ← seeded
  let first ← readView api.VerifiedBenchmarks.operation () { hardware := .H200, limit := 1 } store
  let some cursor := first.nextCursor | throw (IO.userError "FAIL: no cursor")
  let codec := query_param% PageCursor
  let some token := codec.encodeQuery cursor | throw (IO.userError "FAIL: cursor token")
  check "a v2 cursor token" (token.startsWith "v2.")
  check "the token decodes to the cursor" ((codec.decodeQuery (some token)).toOption == some cursor)
  check "a v1 token still decodes" ((codec.decodeQuery (some cursor.toTokenV1)).toOption == some cursor)
  check "a malformed token is a decode error" (codec.decodeQuery (some "v9.nope")).toOption.isNone
  let hardware := query_param% Hardware
  check "enum by wire name" ((hardware.decodeQuery (some "B200")).toOption == some .B200 &&
    hardware.encodeQuery .GB300 == some "GB300")
  check "unknown enum value refused" (hardware.decodeQuery (some "A100")).toOption.isNone
  IO.println "PASS URL codecs: v2 cursor tokens (v1 still decode), closed enums by name"

def main : IO Unit := do
  views
  owners
  urlCodecs

end GoldenApiRun
