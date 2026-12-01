import LeanApi.Core.Principal

/-! # Publishing a plain operation (contract derivation)

`derive_operation f` (also run by an `Api` declaration for each listed function) reads the
operation contract off the type of an ordinary `def`:

```
def borrow (me : Signed) (book : Ref Book) : Op BorrowError (Ref Loan) := …
```

* the parameter whose type is a `Principal` or an `ExternalPrincipal` (or `Option` of one) is
  the actor, never input;
* every other explicit parameter becomes a field of the generated `borrow.Input` record;
* `Op ε α` publishes a command, `ReadOp ε α` a query; `ε` is the closed error, `α` the output.

It generates, next to `f` (all are ordinary declarations you can `#check`):

```
f.Input                 : Type                       -- record of the non-actor arguments
f.Requirements          : Resources → Type 1         -- typed capabilities f's body uses
f.Requirements.infer    : [capabilities…] → f.Requirements resources
f.portableRequirements  : f.Requirements portableResources
f.flowWithResources     : {resources} → f.Requirements resources → {Scope} → (args…) →
                          Flow kind Scope ε α resources
f.Actor                 : Type → Type                -- `fun Scope => SignedIn` (or `Unit`)
f.bodyWithResources     : {resources} → f.Requirements resources → {Scope} → f.Actor Scope →
                          f.Input → Flow kind Scope ε α resources
f.uses                  : List Lean.Name             -- external capabilities f calls
f.Progress              : Type                       -- `ExternalCap.Progress C`, or `Unit`
f.operation             : Operation kind f.Actor f.Input α ε
instance : PublishedOperation f kind f.Actor f.Input α ε     -- so `post "/x" f` finds it
```

An operation makes at most one external call (`External.run`), and no storage write (or
session start) may come before it in the body: the runtime runs the call outside the writer
transaction, after the snapshot reads (`op.write_before_external`). The progress type of the
call needs a wire codec: the runtime streams it to the client.

`f.flowWithResources` is `f`'s OWN elaborated body, generalized by LeanDB's requirements
machinery (`LeanDb.Model.Requirements.generalize`) with this layer's targets: the operation
family `portableResources`, LeanDB's `portableStorage` as its storage part, LeanDB's named
portable instances and `portableAuth`. The kernel re-checks the result. Requirements are
exactly the typed capabilities the body's storage and auth calls demanded.

Limitations (reported as errors): `partial`/opaque helpers, implicit/instance parameters, and
argument types that depend on other arguments cannot be published. -/

namespace LeanApi.Core.Publish
open Lean Meta Elab Command LeanDb.Model

/-- What publication abstracts: the operation family, with LeanDB's storage family as its
`toStorageResources`, and the named portable instances of both layers. -/
def targets : Requirements.Targets where
  familyType := mkConst ``Resources
  portable := ``portableResources
  derived := #[(``portableStorage, fun family => mkApp (mkConst ``Resources.toStorageResources) family)]
  instances := Requirements.portableInstances.push ``portableAuth

/-- One step of the unfolded body, for `f.operation.metadata.nodes`. -/
structure Node where
  kind : String
  effect : Contract.OperationKind
  detail : String
  failure : Option String := none
  constraints : List String := []
  /-- A storage write, or a session start (it inserts a session row). -/
  write : Bool := false
  /-- The capability of an `external` step. -/
  capability : Option Lean.Name := none

/-- An `External.run` in a body: the capability's name, the capability and its instance. -/
structure ExternalCall where
  capability : Lean.Name
  type : Expr
  inst : Expr

private def operationRequests : List (Lean.Name × Contract.OperationKind) :=
  [(``RequestF.now, .query), (``RequestF.hashPassword, .command), (``RequestF.verifyCredential, .command),
   (``RequestF.startSession, .command)]

/-- Argument supplied to named parameter `paramName` of request constructor `c`. -/
private def requestNamedArg? (c paramName : Lean.Name) (args : Array Expr) : MetaM (Option Expr) := do
  forallTelescope (← getConstInfo c).type fun binders _ => do
    let names ← binders.mapM fun b => return (← b.fvarId!.getDecl).userName
    return names.findIdx? (· == paramName) >>= (args[·]?)

/-- The entity argument (`T`) of an operation-level request, if any. -/
private def requestEntity (c : Lean.Name) (args : Array Expr) : MetaM String := do
  match ← requestNamedArg? c `T args with
  | some (.const t _) => return t.toString
  | _ => return ""

/-- The failure a rule reports, read off its definition (`Rule.check _ .forbidden`). -/
partial def ruleFailure? (rule : Expr) (fuel : Nat := 16) : MetaM (Option String) := do
  let rule := rule.consumeMData
  let failureOf (err : Expr) : MetaM (Option String) := do
    let .const c _ := err.consumeMData.getAppFn | return none
    if (← getEnv).isConstructor c then return some c.getString! else return none
  if rule.isAppOfArity ``Rule.check 4 then return ← failureOf rule.appArg!
  if rule.isAppOfArity ``Except.error 3 then return ← failureOf rule.appArg!
  if fuel == 0 || rule.hasLooseBVars then return none
  match ← unfoldDefinition? rule with
  | some unfolded => ruleFailure? (← whnfCore unfolded) (fuel - 1)
  | none => return none

/-- Is the last argument a closed `Rule` (a fully applied `Flow.ofRule`, not the instance's own)? -/
private def isClosedRule (args : Array Expr) : MetaM Bool := do
  let some rule := args.back? | return false
  if rule.hasLooseBVars then return false
  return (← whnfR (← inferType rule)).isAppOf ``Except

/-- Ordered storage steps, operation requests, guards, external calls and KDF input fields of
an operation body, collected in a single pass over the request structure. -/
partial def scanFlow (f : Lean.Name) (params : Array Lean.Name) (actors : Array Bool) (inlined : Expr) :
    MetaM (Array Node × List KdfStep × Array ExternalCall) := do
  lambdaTelescope inlined fun binders body => do
    let nodes ← IO.mkRef (#[] : Array Node)
    let externals ← IO.mkRef (#[] : Array ExternalCall)
    let kdf ← IO.mkRef (#[] : Array KdfStep)
    let kdfError ← IO.mkRef (none : Option String)
    let checkKdf (kind : String) (password : Expr) : MetaM Unit := do
      if (← kdfError.get).isSome then return
      let password := password.consumeMData
      match binders.findIdx? (· == password) with
      | some i =>
        if i < params.size then
          if actors[i]! then
            kdfError.set (some s!"its {kind} input is the actor")
          else
            let field := params[i]!.toString
            let step := if kind == "Password.hash" then KdfStep.hash field else KdfStep.verify field
            unless (← kdf.get).contains step do kdf.modify (·.push step)
        else
          kdfError.set (some s!"its {kind} input is not an argument of `{f}`")
      | none =>
        kdfError.set (some s!"`{kind}` must be applied directly to a `Password` argument of `{f}`")
    let failureOf (err : Expr) : MetaM (Option String) := do
      match err.getAppFn with
      | .const c _ => if err.getAppNumArgs == 0 then return some c.getString! else return none
      | _ => return none
    let seen ← IO.mkRef (Std.HashSet.emptyWithCapacity 64 : Std.HashSet Expr)
    let rec visit (e : Expr) : MetaM Unit := do
      -- Every occurrence of an external call counts, even a repeated one.
      if e.isAppOfArity ``RequestF.external 5 then
        let args := e.getAppArgs
        let type := args[2]!
        let capability ← match type.getAppFn with
          | .const name _ =>
            if type.hasLooseBVars || type.hasFVar then
              throwError "cannot publish `{f}`: the capability of its `External.run` must be a closed type, not{indentExpr type}"
            pure name
          | _ => throwError "cannot publish `{f}`: the capability of its `External.run` must be a declared type, not{indentExpr type}"
        nodes.modify (·.push { kind := "external", effect := .command, detail := "", capability := some capability })
        externals.modify (·.push { capability, type, inst := args[3]! })
      if (← seen.get).contains e then return
      seen.modify (·.insert e)
      match e with
      | .app .. =>
        let fn := e.getAppFn
        let args := e.getAppArgs
        if let some node ← Requirements.storageNode? e then
          let effect : Contract.OperationKind := match node.access with
            | .command => .command
            | .query => .query
          nodes.modify (·.push { kind := node.kind, effect, detail := node.entity, constraints := node.constraints,
                                 write := effect == .command })
          -- A view's join legs read their target entities too (ETag validators, invalidation).
          for target in node.joined do
            unless target == node.entity do
              nodes.modify (·.push { kind := node.kind, effect := .query, detail := target })
          let referenced := match fn with
            | .const ``StorageRequest.joinViewPage _ => some `U
            | .const ``StorageRequest.linkField _ => some `T
            | _ => none
          if let (some name, .const request _) := (referenced, fn) then
            if let some (.const target _) ← requestNamedArg? request name args then
              if target.toString != node.entity then
                nodes.modify (·.push { kind := node.kind, effect := .query, detail := target.toString })
        else if let .const c _ := fn then
          if let some (_, effect) := operationRequests.find? (·.1 == c) then
            let detail ← requestEntity c args
            nodes.modify (·.push { kind := c.getString!, effect, detail, write := c == ``RequestF.startSession })
            if c == ``RequestF.hashPassword then
              if let some pw ← requestNamedArg? c `password args then
                checkKdf "Password.hash" pw
            else if c == ``RequestF.verifyCredential then
              if let some pw ← requestNamedArg? c `password args then
                checkKdf "Credential.verify" pw
          else if (c == ``FlowF.check || c == ``Flow.check || c == ``MonadRequire.requireWith) && args.size >= 6 &&
              !args.back!.hasLooseBVars then
            nodes.modify (·.push { kind := "require", effect := .query, detail := "", failure := ← failureOf args.back! })
          else if (c == ``validate && args.size == 5) || (c == ``Flow.ofRule && (← isClosedRule args)) then
            nodes.modify (·.push { kind := "validate", effect := .query, detail := "", failure := ← ruleFailure? args.back! })
          else if (c == ``FlowF.fail || c == ``Flow.fail || c == ``MonadExcept.throw || c == ``MonadExceptOf.throw) &&
              args.size ≥ 4 && !args.back!.hasLooseBVars then
            nodes.modify (·.push { kind := "throw", effect := .query, detail := "", failure := ← failureOf args.back! })
        visit fn
        for arg in args do visit arg
      | .lam _ _ b _ => visit b
      | .forallE .. => pure ()
      | .letE _ _ v b _ =>
        let v' := v.consumeMData
        if binders.contains v' then visit (b.instantiate1 v')
        else visit v; visit b
      | .mdata _ b => visit b
      | .proj _ _ b => visit b
      | _ => pure ()
    visit body
    if let some problem ← kdfError.get then
      throwError "cannot publish `{f}`: {problem}, so the runtime cannot run the KDF before writer admission"
    return (← nodes.get, (← kdf.get).toList, ← externals.get)

/-- The body with its `let`s inlined at their uses. The `do` notation binds the code after a
`match` as a `let` (a join point) ahead of the `match`; inlined, every step comes after the
steps that run before it. -/
def inlineJoinPoints (e : Expr) : MetaM Expr :=
  Meta.transform e (pre := fun
    | .letE _ _ value body _ => return .visit (body.instantiate1 value)
    | _ => return .continue)

/-- An operation makes at most one external call (`nodes`, every occurrence), and nothing before
it writes (`ordered`, the nodes of the body with its join points inlined): the runtime runs the
call outside the writer transaction, between the snapshot reads and the writes. -/
def checkExternalCalls (f : Lean.Name) (nodes ordered : Array Node) : MetaM Unit := do
  let calls := nodes.filter (·.kind == "external")
  if calls.size > 1 then
    let names := ", ".intercalate (calls.toList.filterMap (·.capability) |>.map (·.toString))
    throwError "cannot publish `{f}`: it calls `External.run` {calls.size} times ({names}); an operation makes at most one external call"
  let nodes := ordered
  if let some index := nodes.findIdx? (·.kind == "external") then
    if let some write := (nodes.extract 0 index).find? (·.write) then
      let target := if write.detail.isEmpty then "" else s!" `{write.detail}`"
      let capability := ((nodes[index]?).bind (·.capability)).getD .anonymous
      throwError "cannot publish `{f}`: op.write_before_external: it writes{target} (`{write.kind}`) before `External.run {capability}`. The external call runs outside the writer transaction, after the reads; every write must come after it"

/-- What publication recorded about a published function, for the checks an `Api` entry makes
after `derive_operation` (its declared `uses`, the read-only partition guard). -/
structure PublishedInfo where
  function : Lean.Name
  /-- `f.uses`: the external capabilities it calls. -/
  uses : Array Lean.Name := #[]
  /-- The entities it writes (`FlowMetadata.writeEntities`), as declared names. -/
  writes : Array Lean.Name := #[]
  deriving Inhabited

initialize publishedInfoExt : SimplePersistentEnvExtension PublishedInfo (NameMap PublishedInfo) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun map info => map.insert info.function info
    addImportedFn := fun modules => modules.foldl (init := {}) fun map infos =>
      infos.foldl (init := map) fun map info => map.insert info.function info }

/-- What `derive_operation f` recorded for `f`. -/
def publishedInfo? (env : Environment) (f : Lean.Name) : Option PublishedInfo :=
  (publishedInfoExt.getState env).find? f

/-- A parameter of a published function. -/
structure Parameter where
  name : Lean.Name
  type : Expr
  actor : Bool
  deriving Inhabited

/-- Is `type` an actor (a `Principal` or `ExternalPrincipal` instance, or `Option` of one)? -/
def isActorType (type : Expr) : MetaM Bool := do
  let candidate := if type.isAppOfArity ``Option 1 then type.appArg! else type
  if (← synthInstance? (mkApp (mkConst ``Principal) candidate)).isSome then return true
  return (← synthInstance? (mkApp (mkConst ``ExternalPrincipal) candidate)).isSome

/-- Shape of a published function: parameters, kind, error and output. -/
structure Shape where
  params : Array Parameter
  kind : Contract.OperationKind
  error : Expr
  output : Expr

def shapeOf (f : Lean.Name) : MetaM Shape := do
  let info ← getConstInfo f
  unless info.levelParams.isEmpty do throwError "cannot publish `{f}`: universe-polymorphic operations are not supported"
  forallTelescope info.type fun args result => do
    let (kind, error, output) ← match result.getAppFn, result.getAppArgs with
      | .const ``LeanApi.Core.Op _, #[ε, α] => pure (Contract.OperationKind.command, ε, α)
      | .const ``LeanApi.Core.ReadOp _, #[ε, α] => pure (Contract.OperationKind.query, ε, α)
      | _, _ => throwError "cannot publish `{f}`: its result type{indentExpr result}\nmust be `Op ε α` (read-write) or `ReadOp ε α` (read-only)"
    let mut params := #[]
    let mut actors := 0
    for arg in args do
      let decl ← arg.fvarId!.getDecl
      unless decl.binderInfo.isExplicit do
        throwError "cannot publish `{f}`: parameter `{decl.userName}` must be explicit"
      if decl.type.hasAnyFVar (fun fvar => args.contains (.fvar fvar)) then
        throwError "cannot publish `{f}`: the type of parameter `{decl.userName}` depends on another parameter"
      let actor ← isActorType decl.type
      if actor then actors := actors + 1
      if actors > 1 then throwError "cannot publish `{f}`: at most one actor (`SignedIn`/`Option SignedIn`, or an `ExternalPrincipal`) parameter is supported"
      params := params.push { name := decl.userName.eraseMacroScopes, type := decl.type, actor }
    if error.hasAnyFVar (fun fvar => args.contains (.fvar fvar)) || output.hasAnyFVar (fun fvar => args.contains (.fvar fvar)) then
      throwError "cannot publish `{f}`: the error and output types must not depend on the arguments"
    return { params, kind, error, output }

/-- Constructor names of a closed error type, in declaration order. -/
def failuresOf (error : Expr) : MetaM (List String) := do
  match error.getAppFn with
  | .const c _ =>
    match (← getEnv).find? c with
    | some (.inductInfo info) => return info.ctors.map (·.getString!)
    | _ => return []
  | _ => return []

/-! ## Codecs of published value types

LeanDB derives the codec of a value type reached from a derived record or variant only when the
type is declared in the current module (`Deriving.ensureWire`). A domain usually declares its
closed failures in one module (`Domain.lean`) and publishes the operations that report them in
another (`Api.lean`). A failure with payload variants cannot carry `deriving Domain` (golden spec,
trade-off 5: `PaymentError.declined (code : String) (retryAfter : Option Nat)`), so its codec is
derived when publication reaches it, here, in the publishing module. -/

private def hasWire (ty : Expr) : CommandElabM Bool := liftTermElabM do
  return (← synthInstance? (mkApp (mkConst ``Ontology.Wire) ty)).isSome

/-- Is `c` declared in the domain of the published function `f`: under `f`'s root namespace
(`Shop.PaymentError` for `Shop.checkout`), or, for a function at the root namespace, in
a module of the same library (the same root module) as the publishing one? Framework types
(`Ontology`, `LeanDb`, `LeanApi`, Lean's own) are never in an app's domain. -/
private def inDomain (env : Environment) (f c : Lean.Name) : Bool :=
  let root := fun (name : Lean.Name) => name.components.head?
  if !f.getPrefix.isAnonymous then root f == root c
  else match env.getModuleIdxFor? c with
    | some index => (env.header.moduleNames[index.toNat]?.bind root) == root env.mainModule
    | none => false

/-- An imported closed inductive of `f`'s domain whose codec publication may derive: monomorphic,
not a structure (a record declares `deriving Domain` itself; and a structure such as `Subject`,
`PasswordHash` or an actor is deliberately codec-free), not an entity, and with no private
constructor (a decoder must not build what its declaration keeps private). -/
private def derivableImport (env : Environment) (f c : Lean.Name) : Bool :=
  match env.find? c with
  | some (.inductInfo info) =>
    (env.getModuleIdxFor? c).isSome && inDomain env f c && info.numParams == 0 && info.numIndices == 0 &&
      info.levelParams.isEmpty && !isStructure env c && !info.isRec &&
      !(LeanDb.Model.Deriving.entityDeclarations.getState env).any (·.name == c) &&
      info.ctors.all (!isPrivateName ·)
  | _ => false

/-- The imported types reachable from `ty` that need a codec derived here, each after the
imported types its constructors carry. -/
private partial def importedCodecs (f : Lean.Name) (ty : Expr) : CommandElabM (Array Lean.Name) := do
  let order ← IO.mkRef (#[] : Array Lean.Name)
  let visited ← IO.mkRef ({} : NameSet)
  let rec visit (ty : Expr) : CommandElabM Unit := do
    let env ← getEnv
    for c in ty.getUsedConstants do
      if (← visited.get).contains c then continue
      visited.modify (·.insert c)
      unless derivableImport env f c do continue
      if ← hasWire (mkConst c) then continue
      let some (.inductInfo info) := env.find? c | continue
      for ctor in info.ctors do
        let fields ← liftTermElabM <| forallTelescopeReducing (← getConstInfo ctor).type fun args _ =>
          args.mapM fun arg => (inferType arg : MetaM Expr)
        for field in fields do visit field
      order.modify (·.push c)
  visit ty
  order.get

/-- The codec of a value type a published operation reaches (its error, output, inputs or
progress): LeanDB derives this module's own types; an imported closed inductive of the
function's domain (a payload variant, published from another module) gets its
`Domain` and `Wire` instances derived here, by LeanDB's own derivation, so they are identical to
what `deriving Domain` would give. They are declared under a namespace named after this module,
so two modules that publish the same imported type never declare the same instance name. -/
def ensurePublishedWire (f : Lean.Name) (ty : Expr) : CommandElabM Unit := do
  Deriving.ensureWire ty
  if ← hasWire ty then return
  for c in ← importedCodecs f ty do
    unless ← hasWire (mkConst c) do
      let ns := c.getPrefix ++ `publishedCodecs ++ (← getEnv).mainModule
      LeanApi.Core.Declarations.withRootNamespace ns <|
        Deriving.deriveOne c false (allowPayload := true)

private def kindTerm : Contract.OperationKind → Term
  | .command => mkIdent ``Contract.OperationKind.command
  | .query => mkIdent ``Contract.OperationKind.query

/-- Generate the `Operation` value and its input record for a published function.

`wholeInput`: `f` takes exactly one non-actor argument, and that argument's record type IS the
input (`f.Input` abbreviates it), rather than a record with one field. A published view's read
(`publish … X`) uses it, so its endpoint's input is `X.Params`/`X.Key` itself. `identity`
overrides the operation identity's namespace and name (default: `f`'s prefix and last name). -/
def deriveOperation (f : Lean.Name) (ref : Syntax) (wholeInput : Bool := false)
    (identity : Option (String × String) := none) : CommandElabM Unit := do
  if (← getEnv).contains (f ++ `operation) then return
  let shape ← liftTermElabM <| shapeOf f
  if wholeInput && (shape.params.filter (!·.actor)).size != 1 then
    throwErrorAt ref "cannot publish `{f}` with its argument as the whole input: it must take exactly one argument besides the actor"
  -- Wire codecs for authored value types (error, output, inputs): this module's own, and the
  -- domain's imported closed inductives (`ensurePublishedWire`).
  ensurePublishedWire f shape.error
  ensurePublishedWire f shape.output
  for param in shape.params do
    unless param.actor do ensurePublishedWire f param.type
  for (what, ty) in [("error", shape.error), ("output", shape.output)] ++
      (shape.params.filter (!·.actor)).toList.map (fun p => (s!"argument `{p.name}`", p.type)) do
    unless ← liftTermElabM (return (← synthInstance? (mkApp (mkConst ``Ontology.Wire) ty)).isSome) do
      throwErrorAt ref "cannot publish `{f}`: the {what} type {← liftTermElabM (ppExpr ty)} has no wire codec (entities, rows and actors are never published)"
  let rootIdent := LeanApi.Core.Declarations.rootIdent
  let delabTerm := LeanApi.Core.Declarations.delabTerm
  let inputs := shape.params.filter (!·.actor)
  let inputName := f ++ `Input
  let inputIdent := rootIdent inputName
  if inputs.isEmpty then
    elabCommand (← `(abbrev $inputIdent := Unit))
  else if wholeInput then
    let inputTy ← liftTermElabM <| delabTerm inputs[0]!.type
    elabCommand (← `(abbrev $inputIdent := $inputTy))
  else
    let fieldDecls ← liftTermElabM <| inputs.mapM (m := TermElabM) fun p => do
      let fieldId := mkIdent p.name
      let fieldTy ← delabTerm p.type
      `(Lean.Parser.Command.structSimpleBinder| $fieldId:ident : $fieldTy)
    let fieldsStx : TSyntax ``Lean.Parser.Command.structFields :=
      ⟨Syntax.node .none ``Lean.Parser.Command.structFields #[mkNullNode (fieldDecls.map (·.raw))]⟩
    let ctorId := mkIdent `mk
    elabCommand (← `(structure $inputIdent where $ctorId:ident :: $fieldsStx:structFields deriving LeanDb.Model.Domain))
    if inputs.size == 1 && (← liftTermElabM (whnfR inputs[0]!.type)).isAppOfArity ``Ontology.EntityId 1 then
      let target ← liftTermElabM do delabTerm (← whnfR inputs[0]!.type).appArg!
      let mkIdent' := rootIdent (inputName ++ `mk)
      let projIdent := rootIdent (inputName ++ inputs[0]!.name)
      elabCommand (← `(instance : LeanApi.Core.RouteInput $inputIdent :=
        { Target := $target, targetIdentity := inferInstance,
          parse := fun raw => (Ontology.Ref.parse (T := $target) raw).map $mkIdent',
          reference := $projIdent }))
  let (nodes, kdf, externals) ← liftTermElabM do
    let generalized ← Requirements.generalize targets f (f ++ `flowWithResources)
    let names := shape.params.map (·.name)
    let actors := shape.params.map (·.actor)
    let (nodes, kdf, externals) ← scanFlow f names actors generalized.inlined
    let ordered ← if externals.isEmpty then pure nodes
      else pure (← scanFlow f names actors (← inlineJoinPoints generalized.inlined)).1
    checkExternalCalls f nodes ordered
    return (nodes, kdf, externals)
  -- f.uses and f.Progress: the capability it calls, and what that call streams.
  let usesIdent := LeanApi.Core.Declarations.rootIdent (f ++ `uses)
  let progressIdent := LeanApi.Core.Declarations.rootIdent (f ++ `Progress)
  let uses := (externals.map (·.capability)).toList.eraseDups
  let usesTerms : Array Term := uses.toArray.map fun name => quote name
  elabCommand (← `(def $usesIdent : List Lean.Name := [$usesTerms,*]))
  -- `f.Progress` is `ExternalCap.Progress C`, reduced through the instance (so instance search
  -- sees the type itself, e.g. its `Wire`), or `Unit`.
  let progressType ← match externals[0]? with
    | none => pure (mkConst ``Unit)
    | some call => liftTermElabM <| whnf (mkApp2 (mkConst ``ExternalCap.Progress) call.type call.inst)
  if let some call := externals[0]? then
    ensurePublishedWire f progressType
    unless ← liftTermElabM (return (← synthInstance? (mkApp (mkConst ``Ontology.Wire) progressType)).isSome) do
      throwErrorAt ref "cannot publish `{f}`: the progress type {← liftTermElabM (ppExpr progressType)} of `External.run {call.capability}` has no wire codec; the runtime streams it to the client"
  liftTermElabM do
    Requirements.addDefinition (f ++ `Progress) (mkSort Level.one) progressType
    setReducibleAttribute (f ++ `Progress)
  let progress ← if externals.isEmpty then pure none
    else pure (some (← liftTermElabM (ppExpr progressType)).pretty)
  -- bodyWithResources {resources} requirements {Scope} actor input := flowWithResources … (actor | input.field)…
  liftTermElabM do
    let flow := mkConst (f ++ `flowWithResources)
    forallTelescope (← inferType flow) fun outer result => do
      let resources := outer[0]!
      let requirements := outer[1]!
      let scope := outer[2]!
      let args := outer.extract 3 outer.size
      let actorFamily ← if let some i := shape.params.findIdx? (·.actor) then mkLambdaFVars #[scope] (← inferType args[i]!)
        else pure (.lam `Scope (mkSort Level.one) (mkConst ``Unit) .default)
      Requirements.addDefinition (f ++ `Actor) (← mkArrow (mkSort Level.one) (mkSort Level.one)) actorFamily
      let inputType := mkConst inputName
      withLocalDecl `actor .default (mkApp (mkConst (f ++ `Actor)) scope) fun actor => do
      withLocalDecl `input .default inputType fun input => do
        let mut callArgs := #[]
        for p in shape.params do
          if p.actor then callArgs := callArgs.push actor
          else if wholeInput then callArgs := callArgs.push input
          else callArgs := callArgs.push (← mkAppM (inputName ++ p.name) #[input])
        let invocation := mkAppN flow (#[resources, requirements, scope] ++ callArgs)
        let binders := #[resources, requirements, scope, actor, input]
        Requirements.addDefinition (f ++ `bodyWithResources) (← mkForallFVars binders result) (← mkLambdaFVars binders invocation)
  let ns := f.getPrefix
  let (namespaceText, nameText) := identity.getD (if ns.isAnonymous then "domain" else ns.toString, f.getString!)
  let identity ← `({ namespaceName := $(quote namespaceText), name := $(quote nameText), version := "1" })
  -- Recorded for the `Api` entry's checks (declared `uses`, read-only partitions).
  modifyEnv fun env => publishedInfoExt.addEntry env
    { function := f, uses := uses.toArray,
      writes := (nodes.filterMap fun node =>
        if node.effect == .command && !node.detail.isEmpty then some node.detail.toName else none).toList.eraseDups.toArray }
  let failures ← liftTermElabM <| failuresOf shape.error
  let failureTerms : Array Term := failures.toArray.map fun s => quote s
  let actorText ← liftTermElabM do
    if let some p := shape.params.find? (·.actor) then return (← ppExpr p.type).pretty else return "Unit"
  let nodeTerms : Array Term ← nodes.mapM fun n => do
    let failTerm ← match n.failure with
      | some s => `(some $(quote s))
      | none => `(none)
    let constraintTerms : Array Term := n.constraints.toArray.map fun s => quote s
    let eff := kindTerm n.effect
    let capabilityTerm ← match n.capability with
      | some name => `(some $(quote name))
      | none => `(none)
    `({ kind := $(quote n.kind), effect := $eff, detail := $(quote n.detail), failure := $failTerm,
        constraints := [$constraintTerms,*], capability := $capabilityTerm })
  let pos := (ref.getPos?.map fun position => position.byteIdx).getD 0
  let location := (← getEnv).mainModule.toString.replace "." "/" ++ ".lean:" ++ toString pos
  let kdfTerms : Array Term ← kdf.toArray.mapM fun
    | .hash field => `(LeanApi.Core.KdfStep.hash $(quote field))
    | .verify field => `(LeanApi.Core.KdfStep.verify $(quote field))
  let session := nodes.any (·.kind == "startSession")
  let kind := kindTerm shape.kind
  let opIdent := rootIdent (f ++ `operation)
  let reqIdent := rootIdent (f ++ `Requirements)
  let portIdent := rootIdent (f ++ `portableRequirements)
  let bodyIdent := rootIdent (f ++ `bodyWithResources)
  let actorIdent := rootIdent (f ++ `Actor)
  let errorTerm ← liftTermElabM <| delabTerm shape.error
  let outputTerm ← liftTermElabM <| delabTerm shape.output
  let progressTerm ← match progress with
    | some text => `(some $(quote text))
    | none => `(none)
  let progressCodecTerm ← if progress.isSome then `(some Ontology.Wire.codec) else `(none)
  elabCommand (← `(def $opIdent : LeanApi.Core.Operation $kind $actorIdent $inputIdent ($outputTerm) ($errorTerm) :=
    { contract := Contract.Operation.ofValidated $kind $identity (by decide),
      Requirements := $reqIdent,
      portable := $portIdent,
      bodyWithResources := $bodyIdent,
      metadata := {
        identity := $identity, kind := $kind, failures := [$failureTerms,*],
        source := $(quote location), actor := $(quote actorText),
        nodes := [$nodeTerms,*], establishesSession := $(quote session), kdf := [$kdfTerms,*],
        uses := $usesIdent, progress := $progressTerm },
      Progress := $progressIdent,
      progressCodec := $progressCodecTerm }))
  -- `post "/x" f` / `get "/x" f` find the operation through the function value.
  if (← getEnv).contains `LeanApi.Core.PublishedOperation then
    let fIdent := rootIdent f
    let pubClassIdent := rootIdent `LeanApi.Core.PublishedOperation
    elabCommand (← `(instance : $pubClassIdent $fIdent $kind $actorIdent $inputIdent ($outputTerm) ($errorTerm) :=
      ⟨$opIdent⟩))

end LeanApi.Core.Publish

namespace LeanApi.Core
open Lean Elab Command

/-- Publish a plain operation: derive its input record, closed error, output, actor, typed
requirements and resource-generic body. An `Api` declaration runs this for each listed
function. -/
syntax (name := deriveOperationCmd) "derive_operation " ident : command

elab_rules : command
  | `(derive_operation $f:ident) => do
    let name ← liftCoreM <| realizeGlobalConstNoOverload f
    Publish.deriveOperation name f

end LeanApi.Core
