import LeanApi.Native.Contract
import LeanApi.Core.Api

/-! Checked routes over generated operations. `route_binding% get` binds path
fields. `route_binding% getQuery` also binds all remaining inputs from the query string. -/
namespace LeanApi.Native
open Lean Ontology LeanApi.Core

/-- The segment decoder uses the same Wire encoding as the operation's input record. -/
def PathField.of (name : String) (T : Type) [codec : PathParam T] [Wire T] : PathField :=
  { name, decode := fun segment =>
      (codec.decodePath segment).map (Wire.codec (α := T)).encode |>.mapError
        (fun code => ValidationErrors.single code) }

def QueryFieldBinding.of (name : String) (T : Type) [codec : LeanApi.Core.QueryParam T] [Wire T] : QueryFieldBinding :=
  { parameter := codec.describe name
    decode := fun text => (Wire.codec (α := T)).encode <$> codec.decodeQuery text }

private def explicitBinding (method : LeanApi.Method) (path : String) (fields : List PathField)
    (queryFields : List QueryFieldBinding) : RouteBinding :=
  { method, path, fields, queryFields }

open Meta Elab Term

/-- Elaboration-time route check, shared by `route_binding%` and `app% … api := …`. -/
def checkRoute (method template : String) (operation : Lean.Name) : MetaM Expr := do
  let bindsQuery := method == "getQuery"
  let get := method == "get" || bindsQuery
  unless get || method == "post" do
    throwError "route method must be get, getQuery, or post, not {method}"
  let segments ← match parseRouteTemplate template with
    | .ok segments => pure segments
    | .error message => throwError "route {method} \"{template}\": {message}"
  let type ← instantiateMVars (← getConstInfo operation).type
  unless type.isAppOfArity ``LeanApi.Core.Operation 5 do
    throwError "route {method} \"{template}\": {operation} is not a domain operation"
  let kind ← whnf (type.getArg! 0)
  let fields ← inputFields (type.getArg! 2)
  let names := segments.filterMap fun | .param name => some name | _ => none
  let fieldList := if fields.isEmpty then "it has no input fields"
    else "its input fields are " ++ ", ".intercalate (fields.toList.map Prod.fst)
  let mut pathFields := #[]
  let mut queryFields := #[]
  for name in names do
    let some (_, fieldType) := fields.find? (·.1 == name)
      | throwError "path parameter :{name} in \"{template}\" has no matching input field in {operation}; {fieldList}"
    let some codec ← resolvePathParam? fieldType
      | throwError "path parameter :{name} in \"{template}\" binds {operation} input field {name} : {fieldType}, which has no PathParam instance"
    pathFields := pathFields.push (← mkAppOptM ``PathField.of #[some (toExpr name), some fieldType, some codec, none])
  if get then
    unless kind.isConstOf ``Contract.OperationKind.query do
      throwError "GET \"{template}\" requires a query operation, but {operation} is a command; publish it with post"
    for (name, fieldType) in fields do
      unless names.contains name do
        unless bindsQuery do
          throwError "GET \"{template}\": input field {name} of {operation} is not bound by a path parameter; use getQuery to bind query parameters"
        let some codec ← resolveFieldQueryParam? (type.getArg! 2) name fieldType
          | throwError "query parameter {name} in \"{template}\" binds {operation} input field {name} : {fieldType}, which has no QueryParam instance"
        queryFields := queryFields.push (← mkAppOptM ``QueryFieldBinding.of
          #[some (toExpr name), some fieldType, some codec, none])
  let pathList ← mkListLit (Lean.mkConst ``PathField) pathFields.toList
  let queryList ← mkListLit (Lean.mkConst ``QueryFieldBinding) queryFields.toList
  let methodExpr := Lean.mkConst (if get then ``LeanApi.Method.get else ``LeanApi.Method.post)
  return mkAppN (Lean.mkConst ``explicitBinding) #[methodExpr, toExpr template, pathList, queryList]

syntax (name := routeBindingTerm) "route_binding% " ident str ident : term

@[term_elab routeBindingTerm]
def elabRouteBinding : TermElab := fun stx _ => do
  let method := stx[1].getId.toString
  let some template := stx[2].isStrLit? | throwErrorAt stx[2] "expected a path template"
  let operation ← realizeGlobalConstNoOverloadWithInfo stx[3]
  checkRoute method template operation

end LeanApi.Native
