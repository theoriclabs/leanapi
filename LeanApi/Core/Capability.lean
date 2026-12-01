import Lean.Elab.Tactic.Basic

/-! # External capabilities: typed external work

```
structure SimEngine

instance : ExternalCap SimEngine where
  Request := RunDraft
  Response := ProfilerOutput
  Progress := SimStage
  Failure := EngineFailure
  timeoutMs := 120000

def simulate (draft : RunDraft) : Op SimError ProfilerOutput := do
  match ← External.run SimEngine draft with
  | .ok output => pure output
  | .failed failure => throw (SimError.ofEngine failure)
  | .timedOut => throw .timedOut
  | .cancelled => throw .cancelled
```

A capability is a type `C` naming one external service, with an `ExternalCap C` instance:
the request it takes, the response it gives, the progress it streams, its own closed
failures, and its timeout. `External.run C request` (`LeanApi.Core.Op`) is the operation
step; it is a `.command` request (`RequestF.external`), so a `ReadOp` cannot call it. The
runtime splits an operation at its external call: snapshot reads, the call itself outside
any transaction, then the writes (`LeanApi.Memory.command`). Publication records the
capabilities an operation uses (`f.uses`) and the progress it streams (`f.Progress`).

Each instance also carries its `identity`, filled in by `capability_identity` when the
instance is declared (it cannot be written by hand): the capability's declaration name and
the exact types of the instance. A runtime keys the implementations of several capabilities
by it (`LeanApi.Memory.ExternalMock`). -/

namespace LeanApi.Core
open Lean Meta Elab Tactic

/-- Which capability an `ExternalCap` instance is: `C`'s declaration name, and a fingerprint
of `C` and the instance's four types (fully qualified). Indexed by those types, and built only
by `capability_identity`, so an identity always describes the instance that carries it. -/
structure CapabilityIdentity (C Request Response Progress Failure : Type) where
  private mk ::
  /-- The capability's declaration (`f.uses` lists these). -/
  name : Lean.Name
  /-- `C` and the instance's request, response, progress and failure types. Two instances
  share a fingerprint only if all five types are the same. -/
  fingerprint : String

/-- Fills `CapabilityIdentity C Request Response Progress Failure` for a closed instance. -/
elab "capability_identity" : tactic => liftMetaTactic fun goal => do
  let goalType ← whnfR (← instantiateMVars (← goal.getType))
  unless goalType.isAppOfArity ``CapabilityIdentity 5 do
    throwError "capability_identity: expected a `CapabilityIdentity` goal, got{indentExpr goalType}"
  let types := goalType.getAppArgs
  if types.any (fun type => type.hasFVar || type.hasMVar) then
    throwError "an `ExternalCap` instance must be closed: its capability and its types cannot depend on variables{indentExpr goalType}"
  let name := match types[0]!.getAppFn with
    | .const name _ => name
    | _ => .anonymous
  let fingerprint := ", ".intercalate (types.toList.map toString)
  let ctor := getStructureCtor (← getEnv) ``CapabilityIdentity
  goal.assign (mkAppN (mkConst ctor.name) (types ++ #[toExpr name, toExpr fingerprint]))
  return []

/-- Typed external work: the one door to an external service `C`. Declared in the domain; the
implementation is supplied by the runtime (a mock in memory). -/
class ExternalCap (C : Type) where
  /-- What the operation sends. -/
  Request : Type
  /-- What the service answers on success. -/
  Response : Type
  /-- What the service streams while it works (the command's progress frames). -/
  Progress : Type
  /-- The service's own closed failures. -/
  Failure : Type
  /-- After this long, the runtime stops waiting and the outcome is `.timedOut`. -/
  timeoutMs : Nat
  /-- Filled in automatically when the instance is declared; never written by hand. -/
  identity : CapabilityIdentity C Request Response Progress Failure := by capability_identity

/-- How external work ended. Every alternative is the operation's to handle: a timeout or a
client cancel is an outcome, not a fault. -/
inductive ExternalOutcome (C : Type) [ExternalCap C] where
  | ok (response : ExternalCap.Response C)
  | failed (failure : ExternalCap.Failure C)
  | timedOut
  | cancelled

instance [ExternalCap C] : Inhabited (ExternalOutcome C) := ⟨.cancelled⟩

/-- The capability's declaration name. -/
def ExternalCap.name (C : Type) [ExternalCap C] : Lean.Name := (ExternalCap.identity (C := C)).name

end LeanApi.Core
