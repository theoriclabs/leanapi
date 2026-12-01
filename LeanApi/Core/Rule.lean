import LeanApi.Core.Flow

/-! # Rules: a domain rule carries its failure

```
def Viewer.mayRun (v : Viewer) : Rule SimError (v.allowed = true ∧ v.emailVerified = true) :=
  Rule.check _ .forbidden

def RunDraft.problems (d : RunDraft) : List SimError :=          -- in the browser
  [d.sourceFits.error?, d.manifestFits.error?].filterMap id

def SimulateKernel (viewer : Viewer) (draft : RunDraft) : Op SimError SimReceipt := do
  let ⟨_⟩ ← validate viewer.mayRun                                -- on the server
  …
```

A rule is a value, `Rule ε p`: the proof that `p` holds, or the failure `ε` that says why it
doesn't. The failure is chosen once, where the rule is declared, so every caller reports the
same one. `Rule.check _ err` decides the proposition its declared type names (write `Bool`
conditions as `= true`/`= false`, so `Decidable` is found without unfolding).

`validate` lifts a rule into an `Op` or a `ReadOp` (`MonadValidate`): `let ⟨h⟩ ← validate r`
binds `h : p`, or fails the operation with the rule's error. The same rule runs anywhere else
as plain data (`Rule.error?`), so a browser form shows exactly what the server will refuse.

It replaces `require p err` (deprecated since 0.8.0), which chose the proposition and its
error separately at each call site. -/

namespace LeanApi.Core

/-- A domain rule: a proof of `p`, or the failure `ε` explaining why `p` does not hold. -/
abbrev Rule (ε : Type) (p : Prop) := Except ε (PLift p)

/-- Decide `p`: its proof, or `err`. Under a declared rule type write `Rule.check _ .err`; the
proposition comes from the type. -/
def Rule.check (p : Prop) [Decidable p] (err : ε) : Rule ε p :=
  if h : p then .ok ⟨h⟩ else .error err

/-- The rule's failure, if it does not hold (for forms: `[r₁.error?, r₂.error?].filterMap id`). -/
def Rule.error? : Rule ε p → Option ε
  | .ok _ => none
  | .error err => some err

/-- A rule as one flow step: its proof, or the rule's domain failure. Generic in the family and
the kind, so publication sees `validate` as one step of the body. -/
def Flow.ofRule {resources : Resources} (rule : Rule E p) : Flow k Scope E (PLift p) resources :=
  match rule with
  | .ok proof => .pure proof
  | .error err => .fail err

/-- The operation monads a rule lifts into: `Op ε` and `ReadOp ε` (`LeanApi.Core.Op`). -/
class MonadValidate (ε : outParam Type) (m : Type → Type 1) where
  validateRule : Rule ε p → m (PLift p)

/-- Enforce a rule in an operation: `let ⟨h⟩ ← validate r` binds `h : p`, or fails the
operation with the rule's own error. At `m := Op ε` this is
`validate : Rule ε p → Op ε (PLift p)`; it works in a `ReadOp` too. -/
def validate [MonadValidate ε m] (rule : Rule ε p) : m (PLift p) := MonadValidate.validateRule rule

end LeanApi.Core
