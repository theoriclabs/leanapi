import LeanDb.Model
import LeanContract.Route

namespace LeanApi.Core
open Ontology LeanDb.Model

/-- The pinned Domain derivation needs field metadata for generated input records. -/
instance (priority := low) [FieldType α] : FieldType (Option α) where
  kind := .value
  editor := { FieldType.editor (T := α) with required := false }

/-- A public value that can be carried in one decoded URL path segment. -/
class PathParam (α : Type) where
  encodePath : α → String
  decodePath : String → Except String α

/-- A public value that can be carried in a single query parameter. Encoders and
decoders work with decoded text. Omission is represented by `none`. -/
class QueryParam (α : Type) where
  encodeQuery : α → Option String
  decodeQuery : Option String → Except String α
  isOptional : Bool := false
  enumValues? : Option (List String) := none

/-- Lift a required text codec, including opaque tokens, into a query codec. -/
@[instance_reducible] def QueryParam.ofText (encode : α → String) (decode : String → Except String α)
    (enumValues? : Option (List String) := none) : QueryParam α where
  encodeQuery := some ∘ encode
  decodeQuery value := match value with
    | some text => decode text
    | none => .error "request.missing_query_parameter"
  enumValues?

def QueryParam.describe (name : String) (codec : QueryParam α) : Contract.Http.QueryParameter :=
  ⟨name, codec.isOptional, codec.enumValues?⟩

private def validationResult (value : Validation α) : Except String α :=
  value.mapError (·.first.code)

private def decodeNat (text : String) : Except String Nat := do
  let some n := JsonWire.decimalNat? text | throw "url.invalid_natural"
  if toString n != text then throw "url.noncanonical_natural"
  return n

private def decodeInt (text : String) : Except String Int := do
  let some n := JsonWire.decimalInt? text | throw "url.invalid_integer"
  if toString n != text then throw "url.noncanonical_integer"
  return n

private def decodeBool : String → Except String Bool
  | "true" => .ok true
  | "false" => .ok false
  | _ => .error "url.invalid_boolean"

instance [HasTypeId T] : PathParam (EntityId T) :=
  ⟨EntityId.key, fun text => validationResult (Ref.parse text)⟩
instance : PathParam Nat := ⟨toString, decodeNat⟩
instance : PathParam Int := ⟨toString, decodeInt⟩
instance : PathParam Bool := ⟨toString, decodeBool⟩
instance : PathParam String := ⟨id, fun text =>
  if text.isEmpty || text == "." || text == ".." then .error "path.invalid_segment" else .ok text⟩
instance : PathParam Name := ⟨Name.value, fun text => validationResult (Name.parse text)⟩
instance : PathParam Title := ⟨Title.value, fun text => validationResult (Title.parse text)⟩
instance : PathParam Instant := ⟨Instant.rfc3339, fun text => validationResult (Instant.parse text)⟩

instance [HasTypeId T] : QueryParam (EntityId T) := .ofText EntityId.key (PathParam.decodePath (α := EntityId T))
instance : QueryParam Nat := .ofText toString decodeNat
instance : QueryParam Int := .ofText toString decodeInt
instance : QueryParam Bool := .ofText toString decodeBool
instance : QueryParam String := .ofText id .ok
instance : QueryParam PageCursor := .ofText PageCursor.toToken PageCursor.ofToken
instance : QueryParam OrderDir := .ofText
  (fun | .asc => "asc" | .desc => "desc")
  (fun | "asc" => .ok .asc | "desc" => .ok .desc | _ => .error "url.invalid_order_direction")
  (some ["asc", "desc"])


@[instance_reducible] def QueryParam.optional (inner : QueryParam α) : QueryParam (Option α) where
  encodeQuery value := value.bind inner.encodeQuery
  decodeQuery
    | none => .ok none
    | some text => some <$> inner.decodeQuery (some text)
  isOptional := true
  enumValues? := inner.enumValues?

instance [inner : QueryParam α] : QueryParam (Option α) := inner.optional

/-- A field with a declared default (`limit : Nat := 40` in a view's `X.Params`): omitting the
query parameter selects the default; a present one is decoded as usual. -/
@[instance_reducible] def QueryParam.withDefault (inner : QueryParam α) (default : α) : QueryParam α where
  encodeQuery := inner.encodeQuery
  decodeQuery
    | none => .ok default
    | some text => inner.decodeQuery (some text)
  isOptional := true
  enumValues? := inner.enumValues?

/-- The wire spelling of a `deriving Domain` enum. Used only after checking that the
type is a closed enum. Ordinary Domain records and payload-bearing variants get no
blanket URL codec. -/
@[instance_reducible] private def enumPathParam [Wire α] : PathParam α where
  encodePath value := match Wire.codec.encode value with
    | .str text => text
    | _ => ""
  decodePath text := validationResult (Wire.codec.decode (.str text))

@[instance_reducible] private def enumQueryParam [Domain α] [Wire α] : QueryParam α :=
  .ofText enumPathParam.encodePath enumPathParam.decodePath (some (Domain.cases (T := α)))

private def secretUrlType (type : Lean.Expr) : Bool :=
  [``Password, ``PasswordHash, ``Email, ``Session, ``Disclosure].contains
    (type.getAppFn.constName?.getD .anonymous)

open Lean Meta in
/-- Prefer explicit codecs. The pinned LeanDB records its payload-free Domain enums in
an elaboration registry, which lets the route elaborators supply their codec dictionaries. -/
def resolvePathParam? (type : Expr) : MetaM (Option Expr) := do
  if secretUrlType (← whnfR type) then return none
  if let some codec ← synthInstance? (← mkAppM ``PathParam #[type]) then
    return some codec
  let type ← whnfR type
  if let some name := type.constName? then
    if (Deriving.enumDeclarations.getState (← getEnv)).contains name then
      return some (← mkAppOptM ``enumPathParam #[some type, none])
  return none

open Lean Meta in
/-- Resolve a query codec while allowing only one layer of omission. -/
partial def resolveQueryParam? (type : Expr) : MetaM (Option Expr) := do
  let type ← whnfR type
  if secretUrlType type then return none
  if type.isAppOfArity ``Option 1 then
    let inner := type.appArg!
    if (← whnfR inner).isAppOfArity ``Option 1 then return none
    let some codec ← resolveQueryParam? inner | return none
    return some (← mkAppM ``QueryParam.optional #[codec])
  if let some codec ← synthInstance? (← mkAppM ``QueryParam #[type]) then
    return some codec
  if let some name := type.constName? then
    if (Deriving.enumDeclarations.getState (← getEnv)).contains name then
      return some (← mkAppOptM ``enumQueryParam #[some type, none, none])
  return none

open Lean Meta in
/-- The query codec of field `field : type` of the input record `input`. A field with a
declared default value (a view's `order`, `dir`, `limit`) may be omitted: the default applies
(`QueryParam.withDefault`). Generated operation inputs declare no defaults, so their fields
keep the codec of their type. -/
def resolveFieldQueryParam? (input : Expr) (field : String) (type : Expr) : MetaM (Option Expr) := do
  let some codec ← resolveQueryParam? type | return none
  let .const structName _ := (← whnf input).getAppFn | return some codec
  let defaultFn := structName ++ Name.mkSimple field ++ `_default
  let some info := (← getEnv).find? defaultFn | return some codec
  -- Only a closed default (no structure parameters, no other fields) is a constant value.
  unless info.levelParams.isEmpty && !(← whnfR info.type).isForall do return some codec
  unless ← isDefEq info.type type do return some codec
  if (← whnfR type).isAppOfArity ``Option 1 then return some codec
  let some value := info.value? | return some codec
  -- The default's value itself (`40`, `.asc`), not the `_default` constant: Lean 4.36's code
  -- generator fails its IR check ("unknown join point") when a specialized route binding
  -- references a structure's `_default` declaration, whose value is wrapped in `id`.
  let value := if value.isAppOfArity ``id 2 then value.appArg! else value
  if value.hasLooseBVars || value.hasFVar || value.hasMVar then return some codec
  return some (← mkAppM ``QueryParam.withDefault #[codec, value])

/-- Reuse the route elaborator's checked codec for a derived closed enum in a typed client. -/
elab "query_param% " ty:term : term => do
  let type ← Lean.Elab.Term.elabType ty
  let some codec ← resolveQueryParam? type | Lean.throwErrorAt ty "No checked QueryParam for {type}"
  return codec

end LeanApi.Core
