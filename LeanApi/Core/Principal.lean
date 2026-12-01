import LeanApi.Core.Auth

/-! # Gateway identity: `ExternalPrincipal`

```
structure Viewer where
  private mk ::
  subject : Subject
  allowed : Bool
  emailVerified : Bool
  deriving ExternalPrincipal

def AcceptTos (viewer : Viewer) (version : String) : Op SimError Unit := …
```

An app whose users sign in at a gateway (an identity provider at the edge) keeps no password
table. The runtime verifies the gateway's claims and builds the actor from them: a parameter
of an `ExternalPrincipal` type (or `Option` of one) is the operation's actor, never request
input, exactly like a `Principal` (`LeanApi.Core.Publish`).

* `Subject` is the opaque identity digest of a signed-in user. It is stored (`StorageCodec`,
  `SqlScalar`), so rows can be owned by it and filtered on it, but it has no `Wire`,
  `QueryParam` or `PathParam`: it can never arrive as request input or leave in a response.
* `VerifiedClaims` are the claims the runtime verified. Only a runtime (or an in-memory test)
  builds them (`Trusted.verifiedClaims`).
* `deriving ExternalPrincipal` requires a `private mk ::` structure with a field
  `subject : Subject`; every other field is a `Bool`, `String` or `Option String`, bound to the
  verified claim of the same name. Nothing else can construct the actor. -/

namespace LeanApi.Core
open Ontology LeanDb.Model

/-- The opaque identity digest of a gateway-verified user. Stored, compared and filtered on,
never sent or received: it has no `Wire`, `QueryParam` or `PathParam` instance. -/
structure Subject where
  private mk ::
  digest : String
  deriving BEq, DecidableEq, Hashable, Repr

/-- Storage (not wire) representation: the digest text. -/
def Subject.storageCodec : Codec Subject where
  schema := .named { packageName := "leanapi", name := "Subject" } "storage/1" .string
  encode subject := .str subject.digest
  decode value := do pure ⟨← JsonWire.string value⟩

instance : StorageCodec Subject := ⟨Subject.storageCodec⟩
/-- An entity column with no form editor: the runtime fills it, never a user. -/
instance : FieldType Subject := ⟨.scalar, ⟨.none, false⟩⟩
/-- A `Subject` column is TEXT, so rows can be indexed, filtered and ordered by owner. -/
instance : SqlScalar Subject := ⟨.text, fun subject => .ok (some (.text subject.digest)), false⟩

/-- Claims the runtime verified for one request: the subject and the named claims. No public
constructor: a runtime (or an in-memory test) builds them with `Trusted.verifiedClaims`. -/
structure VerifiedClaims where
  private mk ::
  subject : Subject
  claims : List (String × String)

/-- The verified claim `name`, if present. -/
def VerifiedClaims.claim? (verified : VerifiedClaims) (name : String) : Option String :=
  verified.claims.lookup name

/-- A boolean claim: `"true"` or `"false"`; an absent claim is `false`. Any other value is not
a valid claim (`none`), so the principal is not built. -/
def VerifiedClaims.flag? (verified : VerifiedClaims) (name : String) : Option Bool :=
  match verified.claim? name with
  | none => some false
  | some "true" => some true
  | some "false" => some false
  | some _ => none

namespace Trusted
/-- Runtime boundary: the subject of a gateway-verified user (a digest of its user id). -/
def subject (digest : String) : Subject := ⟨digest⟩
/-- Runtime boundary: claims the runtime has verified (the gateway's signature or shared secret). -/
def verifiedClaims (subject : Subject) (claims : List (String × String)) : VerifiedClaims :=
  ⟨subject, claims⟩
end Trusted

/-- Types the runtime builds from gateway-verified claims (an app's own `Viewer`, declared with
`deriving ExternalPrincipal`). A published operation's parameter of such a type (or `Option` of
one) is the actor, never request input. -/
class ExternalPrincipal (A : Type) where
  subject : A → Subject
  /-- Runtime only: the actor for these claims, or `none` if they do not describe one. -/
  trusted : VerifiedClaims → Option A

end LeanApi.Core

namespace LeanApi.Core.Declarations
open Lean Elab Command Meta

/-- The claim reader for an `ExternalPrincipal` field type, if it is one. -/
private def claimReader (type : Expr) : MetaM (Option String) := do
  let type ← whnfR type
  if type.isConstOf ``Bool then return some "flag"
  if type.isConstOf ``String then return some "string"
  if type.isAppOfArity ``Option 1 && (← whnfR type.appArg!).isConstOf ``String then return some "optional"
  return none

/-- `structure Viewer where private mk :: subject : Subject … deriving ExternalPrincipal`: the
runtime may build this type from verified claims; nothing else can construct it. -/
initialize registerDerivingHandler ``LeanApi.Core.ExternalPrincipal fun names => do
  for name in names do
    let env ← getEnv
    unless isStructure env name do
      throwError "deriving ExternalPrincipal requires a structure with `private mk ::` and a field `subject : Subject`; {name} is not a structure"
    unless (getStructureParentInfo env name).isEmpty do
      throwError "deriving ExternalPrincipal: {name} must not extend another structure"
    let ctor := getStructureCtor env name
    unless isPrivateName ctor.name do
      throwError "deriving ExternalPrincipal requires `private mk ::`, so only the runtime can construct {name}"
    let fields := getStructureFields env name
    unless fields.contains `subject do
      throwError "deriving ExternalPrincipal requires a field `subject : Subject`; {name} has none"
    let claims ← fields.mapM fun field => do
      let type ← liftTermElabM <| forallTelescopeReducing (← getConstInfo (name ++ field)).type fun _ body => whnfR body
      if field == `subject then
        unless type.isConstOf ``LeanApi.Core.Subject do
          throwError "deriving ExternalPrincipal: field `subject` of {name} must have type `Subject`"
        return (field, "subject")
      match ← liftTermElabM (claimReader type) with
      | some reader => return (field, reader)
      | none =>
        throwError "deriving ExternalPrincipal: field `{field}` of {name} has type {← liftTermElabM (ppExpr type)}; a claim field must be `Bool`, `String` or `Option String`"
    let claimsIdent := mkIdent `claims
    let values : Array Term ← claims.mapM fun (field, reader) => do
      let claimName : Term := quote field.toString
      match reader with
      | "subject" => `(LeanApi.Core.VerifiedClaims.subject $claimsIdent)
      | "flag" => `((← LeanApi.Core.VerifiedClaims.flag? $claimsIdent $claimName))
      | "string" => `((← LeanApi.Core.VerifiedClaims.claim? $claimsIdent $claimName))
      | _ => `(LeanApi.Core.VerifiedClaims.claim? $claimsIdent $claimName)
    let ty := rootIdent name
    let subjectProj := rootIdent (name ++ `subject)
    elabCommand (← `(instance : LeanApi.Core.ExternalPrincipal $ty where
      subject := $subjectProj
      trusted := fun ($claimsIdent : LeanApi.Core.VerifiedClaims) => do
        return (⟨$values,*⟩ : $ty)))
  return true

end LeanApi.Core.Declarations
