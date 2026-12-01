/- `spec/Api.lean`'s published surface: one `publish <audience>` entry per view, and the two
   commands with their audiences and declared capabilities (THE-286, LAPI-3). The checks below
   run when this module compiles; `GoldenApiRun.lean` runs the endpoints in memory and
   `TestsNative/PublishViews.lean` serves them over HTTP. -/
import TestsCore.GoldenViews
open LeanDb.Model LeanApi.Core

namespace GoldenViews
open Benchmarks AppData

/-! ## What an api rejects (before anything is published) -/

def Ping : ReadOp Empty String := pure "pong"

/--
error: audience mismatch: `.authenticated` serves a signed-in caller, but `Ping` takes no actor parameter; publish it `.public`, or take the actor as a parameter
-/
#guard_msgs in
def actorless : Api := [get .authenticated "/ping" Ping]

/--
error: `.ownerOnly` publishes a principal-scoped view (`publish .ownerOnly "/p/:id" View`); publish the operation `AcceptTos` `.authenticated`
-/
#guard_msgs in
def ownerOp : Api := [post .ownerOnly "/tos" AcceptTos]

/--
error: `AcceptTos` declares (uses := [SimEngine]) but never calls `External.run` on it; declare (uses := [])
-/
#guard_msgs in
def extraUses : Api := [post .authenticated "/tos" AcceptTos (uses := [SimEngine])]

/--
error: `post "/tos" AcceptTos`: a command's response is never cached
-/
#guard_msgs in
def cachedCommand : Api := [post .authenticated "/tos" AcceptTos (cache := .publicETag)]

/--
error: SavedUserRun is principal-scoped (principal := owner); publish it .ownerOnly
-/
#guard_msgs in
def authenticatedOwner : Api := [publish .authenticated "/r/:id" SavedUserRun]

/--
error: path parameter `:name` in "/views/seed/:name" has no matching argument of `PlaygroundSeed` (fields of PlaygroundSeed.Key: slug)
-/
#guard_msgs in
def wrongKey : Api := [publish .public "/views/seed/:name" PlaygroundSeed]

/--
error: a view makes no external calls; `(uses := […])` belongs to a `post`
-/
#guard_msgs in
def viewUses : Api := [publish .public "/views/kernels" KernelCatalog (uses := [SimEngine])]

/-! ## The published surface (`spec/Api.lean`, verbatim) -/

def api : Api := [
  publish .public        "/views/benchmarks"     VerifiedBenchmarks,
  publish .public        "/views/kernels"        KernelCatalog,
  publish .public        "/views/kernel/:kernel" KernelDetail (cache := .publicRevalidate 300),
  publish .public        "/views/seed/:slug"     PlaygroundSeed,
  publish .ownerOnly     "/views/run/:id"        SavedUserRun,
  post    .authenticated "/runs"                 SimulateKernel (uses := [SimEngine]),
  post    .authenticated "/tos"                  AcceptTos]

/-! ## What publication generated -/

-- `.cursor` views: the endpoint's input is `X.Params`; `.byId`/`.byKey`: `X.Key`, the path's
-- fields as arguments. The error type is `Empty`: a bad cursor or parameter is a decode error.
example : Endpoint VerifiedBenchmarks.Params Empty (PageResult VerifiedBenchmarks) := api.VerifiedBenchmarks
example : Endpoint KernelCatalog.Params Empty (PageResult KernelCatalog) := api.KernelCatalog
example : Ref Kernel → Endpoint KernelDetail.Params Empty (PageResult KernelDetail) := api.KernelDetail
example : String → Endpoint PlaygroundSeed.Key Empty (Option PlaygroundSeed) := api.PlaygroundSeed
example : Ref UserRun → Endpoint SavedUserRun.Key Empty (Option SavedUserRun) := api.SavedUserRun
example : Endpoint SimulateKernel.Input SimError SimReceipt := api.SimulateKernel
example : SavedUserRun.published.Input = SavedUserRun.Key := rfl
example : VerifiedBenchmarks.published.Input = VerifiedBenchmarks.Params := rfl

-- The owner is the actor, bound from `ExternalPrincipal.subject`; a public view takes none.
example : SavedUserRun.published.Actor Unit = Viewer := rfl
example : VerifiedBenchmarks.published.Actor Unit = Unit := rfl
#guard SavedUserRun.published.operation.metadata.actor == "Viewer"

-- Audiences and cache policies: `.publicETag` by default for a public view, private otherwise.
#guard (api.map fun e => (e.path, e.endpoint.audience)) == ([("/views/benchmarks", some .public), ("/views/kernels", some .public),
   ("/views/kernel/:kernel", some .public), ("/views/seed/:slug", some .public),
   ("/views/run/:id", some .ownerOnly), ("/runs", some .authenticated), ("/tos", some .authenticated)] :
    List (String × Option Audience))
#guard (api.map fun e => e.endpoint.cache) == ([.publicETag, .publicETag, .publicRevalidate 300, .publicETag,
  .privateNoStore, .privateNoStore, .privateNoStore] : List CachePolicy)
#guard (api.map fun e => (e.method, e.endpoint.kind)) == ([(.get, .query), (.get, .query), (.get, .query),
  (.get, .query), (.get, .query), (.post, .command), (.post, .command)] : List (Method × Contract.OperationKind))

-- The remaining `X.Params` fields are query parameters, by name: the closed enum filter with
-- its values; `order`, `dir`, `limit` (defaulted) and `cursor` optional.
#guard api.VerifiedBenchmarks.queryParams.map (fun p => (p.name, p.optional, p.enumValues?)) ==
  [("hardware", false, some ["H200", "B200", "B300", "GB300"]),
   ("order", true, some ["absErrorBps", "actualNs", "simulatedNs"]), ("dir", true, some ["asc", "desc"]),
   ("limit", true, none), ("cursor", true, none)]
#guard api.KernelCatalog.queryParams.map (fun p => (p.name, p.optional)) ==
  [("family", true), ("order", true), ("dir", true), ("limit", true), ("cursor", true)]
-- `:kernel` is bound from the path, so it is not a query parameter.
#guard api.KernelDetail.endpoint.queryParams.map (·.name) == ["order", "dir", "limit", "cursor"]
#guard api.KernelDetail.endpoint.pathParams == ["kernel"]
#guard api.PlaygroundSeed.endpoint.queryParams.isEmpty && api.SavedUserRun.endpoint.queryParams.isEmpty
#guard (api.PlaygroundSeed "rmsnorm-a").concretePath == "/views/seed/rmsnorm-a"

-- `readEntities` (ETag validators and invalidation) are the base entity and the joined ones.
#guard VerifiedBenchmarks.published.operation.metadata.readEntities ==
  ["GoldenViews.Benchmarks.KernelRun", "GoldenViews.Benchmarks.Kernel"]
#guard KernelDetail.published.operation.metadata.readEntities ==
  ["GoldenViews.Benchmarks.KernelRun", "GoldenViews.Benchmarks.Kernel", "GoldenViews.Benchmarks.BenchmarkCampaign"]
#guard SavedUserRun.published.operation.metadata.readEntities == ["GoldenViews.AppData.UserRun"]
#guard VerifiedBenchmarks.published.operation.metadata.writeEntities.isEmpty

-- One view, one publication: its operation is named after the view.
#guard VerifiedBenchmarks.published.operation.contract.identity.namespaceName == "GoldenViews"
#guard VerifiedBenchmarks.published.operation.contract.identity.name == "VerifiedBenchmarks"
#guard SavedUserRun.published.operation.metadata.failures.isEmpty

-- The command's declared capability is exactly what it calls.
#guard SimulateKernel.uses == [``SimEngine] && AcceptTos.uses == []
#guard SimulateKernel.operation.metadata.writeEntities == ["GoldenViews.AppData.UserRun"]

-- A view is published once.
/--
error: VerifiedBenchmarks is already published (`VerifiedBenchmarks.published`); a view has one publication
-/
#guard_msgs in
def again : Api := [publish .public "/again" VerifiedBenchmarks]

end GoldenViews

namespace PrincipalOwnerViewCheck
open LeanDb.Model LeanApi.Core

structure Member where
  email : String
  deriving Entity

structure SignedIn where
  private mk ::
  id : Ref Member
  deriving Principal

structure MemberNote where
  owner : Ref Member
  body : String
  deriving Entity

view% OwnedMemberNote from MemberNote where
  fields := [id, body]
  principal := owner
  page := .byId

def memberApi : Api := [
  publish .ownerOnly "/member/note/:id" OwnedMemberNote (actor := SignedIn)]

example : OwnedMemberNote.published.Actor Unit = SignedIn := rfl
#guard OwnedMemberNote.published.operation.metadata.actor == "SignedIn"

end PrincipalOwnerViewCheck
