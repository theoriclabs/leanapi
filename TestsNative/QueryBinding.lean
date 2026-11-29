import LeanApi.Native
import LeanApi.Runtime.TestClient

namespace QueryBindingFixture
open LeanApi.Core LeanDb.Model

structure Document where
  name : Name
  deriving Entity

inductive Mode where
  | live | archived
  deriving Domain, BEq

structure SearchResult where
  mode : Mode
  delta : Int
  enabled : Bool
  text : String
  limit : Option Nat
  sort : Option Mode
  deriving Domain, BEq

def search (mode : Mode) (text : String) (enabled : Bool) (delta : Int)
    (limit : Option Nat) (sort : Option Mode) : ReadOp Empty SearchResult :=
  pure { mode, text, enabled, delta, limit, sort }

def byPath (id : Nat) (active : Bool) (label : String) : ReadOp Empty String :=
  pure s!"{id}:{active}:{label}"

def save (mode : Mode) (text : String) : Op Empty String :=
  pure (if mode == .live then text else text.toUpper)

def api : Api := [
  getQuery "/search/:mode" search,
  get "/by-path/:id/:active/:label" byPath,
  post "/save/:mode" save
]

-- The portable endpoint has the same query metadata and path encoding as the native binding.
#guard api.search.endpoint.queryParams.map (fun p => (p.name, p.optional, p.enumValues?)) ==
  [("text", false, none), ("enabled", false, none), ("delta", false, none),
   ("limit", true, none), ("sort", true, some ["live", "archived"])]
#guard (api.search .live).concretePath == "/search/live"
#guard (api.byPath 7 true "café/a+b, !").concretePath == "/by-path/7/true/caf%C3%A9%2Fa%2Bb%2C%20%21"

end QueryBindingFixture

app% QueryBindingFixture.app where
  api := QueryBindingFixture.api

namespace QueryBindingFixture
open LeanApi LeanApi.Native

def checks : IO Unit := do
  let codecs ← IO.ofExcept (Contract.Http.codecs.mapError reprStr)
  let .ok _ := app.build codecs
    | throw (IO.userError "app publication failed to validate")
  let binding := route_binding% getQuery "/search/:mode" search.operation
  let .ok _ := binding.validate false search.operation.contract.inputCodec.schema
    | throw (IO.userError "typed GET binding failed to validate")
  let handler : App := fun req =>
    match inputFromRequest codecs binding search.operation.contract req with
    | .error reply => pure reply
    | .ok result => pure (Res.json (search.operation.contract.inputCodec.encode result))
  let service := Service.ofRouter (Router.build! [{ method := .get, template := binding.routerTemplate, handler }])
  let canonical := "/search/live?delta=-7&enabled=false&text=caf%C3%A9+%2B%26%2F%3F%3D%25"
  let expect := fun target status expected => do
    let reply ← Test.get service target
    unless (reply.status, reply.header? "x-leanapp-error") == (status, expected) do
      throw (IO.userError s!"{target}: expected {status} / {expected}, got {reply.status} / {reply.headers}")
    if status == 400 && reply.body != "{\"error\":\"badRequest\"}" then
      throw (IO.userError s!"{target}: unexpected bad request body: {reply.body}")
    pure reply
  let reply ← expect canonical 200 none
  let input ← IO.ofExcept <| search.operation.contract.inputCodec.decode (reply.json?.getD .null) |>.mapError reprStr
  unless input.mode == .live && input.delta == -7 && !input.enabled &&
      input.text == "café +&/?=%" && input.limit.isNone && input.sort.isNone do
    throw (IO.userError "encoded query or absent options decoded incorrectly")
  let reply ← expect (canonical ++ "&limit=9007199254740993&sort=archived") 200 none
  let input ← IO.ofExcept <| search.operation.contract.inputCodec.decode (reply.json?.getD .null) |>.mapError reprStr
  unless input.limit == some 9007199254740993 && input.sort == some .archived do
    throw (IO.userError "present options decoded incorrectly")
  for (target, code) in [
      ("/search/live?enabled=false&text=", "request.missing_query_parameter"),
      ("/search/live?delta=01&enabled=false&text=", "request.invalid_query_parameter"),
      (canonical ++ "&limit=", "request.invalid_query_parameter"),
      (canonical ++ "&sort=bogus", "request.invalid_query_parameter"),
      (canonical ++ "&limit=1&l%69mit=2", "request.duplicate_query_parameter"),
      (canonical ++ "&mode=archived", "request.unknown_query_parameter"),
      (canonical ++ "&sort=%FF", "request.malformed_query"),
      ("/search/bogus?delta=-7&enabled=false&text=", "request.decode")] do
    discard <| expect target 400 (some code)
  discard <| expect "/search/archived?delta=0&enabled=true&text=" 200 none
  unless (← Test.get service (canonical ++ "&limit=%GG")).status == 400 do
    throw (IO.userError "invalid percent escape was accepted")
  let body ← Test.request service "GET" canonical [] "{}"
  unless body.status == 400 && body.header? "x-leanapp-error" == some "request.unexpected_body" do
    throw (IO.userError "GET body was accepted")

#eval checks

def emit (out : System.FilePath) : IO Unit :=
  app.emitClient out

end QueryBindingFixture

def main (args : List String) : IO Unit := do
  let [out] := args | throw (IO.userError "expected one generated-client output directory")
  QueryBindingFixture.emit out
