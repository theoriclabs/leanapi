/- The published surface of the external-work checks (THE-288, LAPI-5), in a module of its own,
   as the golden spec's `spec/Api.lean`: it publishes the domain's views (`.public`,
   `.ownerOnly`) and commands (`SimulateKernel (uses := [SimEngine])`), whose error type
   `SimError` (payload variants, no `deriving`) is declared in `ExternalCapDomain.lean`. Its codec
   is derived here, by publication.

   Three apis share the capability: the gateway api (`ExtLab.api`, `ExternalPrincipal` actors),
   a public one (`ExtLabPublic.api`, no actor) and one with accounts (`ExtLabMembers.api`,
   `Principal` actors from sessions). `ExternalCapTests.lean` serves all three. -/
import TestsNative.ExternalCapDomain

namespace ExtLab
open LeanDb.Model LeanApi.Core Benchmarks AppData

/-- Defined in the publishing module, failing with the imported `SimError`. -/
def CheckDraft (draft : RunDraft) : Op SimError Unit := do
  let ⟨_⟩ ← validate draft.sourceFits
  let ⟨_⟩ ← validate draft.calibrated

def api : Api := [
  publish .public        "/views/kernels" KernelCatalog,
  publish .ownerOnly     "/views/run/:id" SavedUserRun,
  post    .public        "/drafts/check"  CheckDraft,
  post    .authenticated "/runs"          SimulateKernel (uses := [SimEngine]),
  post    .authenticated "/tos"           AcceptTos]

-- The payload variants of the imported failure have their codec.
#guard (Ontology.Wire.codec (α := SimError)).encode (.compileFailed "bad" (some 3)) ==
  Lean.Json.mkObj [("tag", "compileFailed"), ("value", Lean.Json.mkObj [("detail", "bad"),
    ("line", Lean.Json.mkObj [("tag", "some"), ("value", (3 : Nat))])])]
#guard (Ontology.Wire.codec (α := SimError)).decode
  ((Ontology.Wire.codec (α := SimError)).encode (.uncalibrated .GB300)) matches .ok (.uncalibrated .GB300)
#guard SimulateKernel.operation.metadata.uses == [``SimEngine]
#guard SimulateKernel.operation.metadata.progress == some "SimStage"
#guard CheckDraft.operation.metadata.uses.isEmpty
example : Endpoint SimulateKernel.Input SimError SimReceipt := api.SimulateKernel

end ExtLab

/-! ## An api with no accounts -/

namespace ExtLabPublic
open LeanDb.Model LeanApi.Core ExtLab

structure Run where
  hardware : Hardware
  output : ProfilerOutput
  createdAt : Time
  deriving Entity

structure Receipt where
  run : Ref Run
  output : ProfilerOutput
  deriving Domain

def Simulate (draft : RunDraft) : Op SimError Receipt := do
  let ⟨_⟩ ← validate draft.sourceFits
  let output ← match ← External.run SimEngine draft with
    | .ok output => pure output
    | .failed failure => throw (SimError.ofEngine failure)
    | .timedOut => throw .timedOut
    | .cancelled => throw .cancelled
  let now ← Clock.now
  let run ← Run.insert { hardware := draft.hardware, output, createdAt := now }
  pure { run, output }

def api : Api := [post .public "/runs" Simulate (uses := [SimEngine])]

end ExtLabPublic

/-! ## An api with accounts -/

namespace ExtLabMembers
open LeanDb.Model LeanApi.Core ExtLab

structure Member where
  email : String
  deriving Entity
constraint Member.byEmail : unique email

structure Login where
  member : Ref Member
  hash : PasswordHash
  deriving Entity

credential Login.member Login.hash

structure SignedIn where
  private mk ::
  id : Ref Member
  deriving Principal

structure Run where
  member : Ref Member
  output : ProfilerOutput
  createdAt : Time
  deriving Entity

inductive JoinError where
  | taken

def join (email : String) (password : Password) : Op JoinError Session := do
  match ← Member.insert { email } with
  | .error .byEmail => throw .taken
  | .ok id =>
    let _ ← Login.insert { member := id, hash := ← password.hash }
    Auth.startSession id

structure Receipt where
  run : Ref Run
  output : ProfilerOutput
  deriving Domain

def Simulate (me : SignedIn) (draft : RunDraft) : Op SimError Receipt := do
  let output ← match ← External.run SimEngine draft with
    | .ok output => pure output
    | .failed failure => throw (SimError.ofEngine failure)
    | .timedOut => throw .timedOut
    | .cancelled => throw .cancelled
  let now ← Clock.now
  let run ← Run.insert { member := me.id, output, createdAt := now }
  pure { run, output }

def api : Api := [
  post "/join" join,
  post .authenticated "/runs" Simulate (uses := [SimEngine])]

end ExtLabMembers
