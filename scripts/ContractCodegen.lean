import LeanContract.Codegen

/-! The server-free client generation fixture of `scripts/check_contract_codegen.mjs`.

`lake env lean --run scripts/ContractCodegen.lean OUT` writes a generated client into `OUT` from a
portable `ClientSpec`, with no LeanAPI, LeanDB or socket module loaded. The spec has the shapes a
v0.8 application publishes:
- `catalog`: a `view%` v2 `.cursor` view: `GET /views/catalog`, error `Empty`, the `X.Params`
  fields as query parameters (optional enum and boolean filters, the order and direction enums,
  the limit, an optional `v2.` cursor), and a `PageResult` reply.
- `entry`: a `.byKey` view: `GET /views/entry/:slug`, error `Empty`, reply `Option Row`.
- `run`: a command calling `External.run` (`POST /jobs`), streaming a closed `Stage` progress,
  with domain errors at 422 and 409.
- `touch`: a command without an external call, so its progress is `Unit`: no stream.
- `legacy`: a milestone-1 RPC operation (no route: POST and the request envelope).

Generic names only: the fixture is about wire shapes, not a domain. -/
namespace ContractCodegenFixture
open Ontology Contract Contract.Generate

def ident (name : String) : OperationId := ⟨"fixture", name, "1"⟩

def enum (name : String) (cases : List String) (package := "fixture") : WireSchema :=
  .named ⟨package, name⟩ "1" (.variant (cases.map (·, .unit)))

def status : WireSchema := enum "Status" ["open", "closed", "archived"]
def orderField : WireSchema := enum "Catalog.OrderField" ["title", "score"]
def orderDir : WireSchema := enum "OrderDir" ["asc", "desc"] (package := "leandb")
def pageCursor : WireSchema := .named ⟨"leandb", "PageCursor"⟩ "1" .string
def empty : WireSchema := .named ⟨"lean", "Empty"⟩ "1" (.variant [])
def itemRef : WireSchema := .named ⟨"fixture", "Item"⟩ "ref/2" .natural
def stage : WireSchema := enum "Stage" ["queued", "running", "finishing"]

def row : WireSchema := .named ⟨"fixture", "Catalog"⟩ "1" (.record
  [("id", itemRef), ("title", .string), ("status", status), ("score", .integer)])

def pageResult : WireSchema := .named ⟨"leandb", "PageResult<fixture/Catalog>"⟩ "1" (.record
  [("rows", .array row), ("nextCursor", .option pageCursor), ("totalCount", .option .natural)])

def catalogParams : WireSchema := .named ⟨"fixture", "Catalog.Params"⟩ "1" (.record
  [("status", .option status), ("featured", .option .boolean), ("order", orderField),
   ("dir", orderDir), ("limit", .natural), ("cursor", .option pageCursor)])

def entryKey : WireSchema := .named ⟨"fixture", "Entry.Key"⟩ "1" (.record [("slug", .string)])

def jobError : WireSchema := .named ⟨"fixture", "JobError"⟩ "1" (.variant
  [("invalid", .unit), ("busy", .unit), ("rejected", .record [("reason", .string)])])

def receipt : WireSchema := .named ⟨"fixture", "Receipt"⟩ "1" (.record
  [("job", itemRef), ("elapsed", .natural)])

def info (name : String) (kind : OperationKind) (input output error : WireSchema) : OperationInfo :=
  ⟨ident name, kind, input, output, error⟩

def operations : List ClientOperation := [
  { operation := info "catalog" .query catalogParams pageResult empty, path := "/views/catalog",
    describePolicy := "public" },
  { operation := info "entry" .query entryKey (.option row) empty, path := "/views/entry/:slug",
    describePolicy := "public" },
  { operation := info "run" .command (.record [("source", .string)]) receipt jobError, path := "/jobs",
    maxBodyBytes := some 65536, describePolicy := "authenticated" },
  { operation := info "touch" .command (.record [("id", itemRef)]) .unit empty, path := "/touch",
    describePolicy := "authenticated" },
  { operation := info "legacy" .command (.record [("note", .string)]) .string jobError,
    path := "/rpc/legacy" }]

def routes : List ClientRoute := [
  { identity := ident "catalog", method := "GET", path := "/views/catalog",
    queryParams := [
      { name := "status", optional := true, enumValues? := some ["open", "closed", "archived"] },
      { name := "featured", optional := true },
      { name := "order", enumValues? := some ["title", "score"] },
      { name := "dir", enumValues? := some ["asc", "desc"] },
      { name := "limit" },
      { name := "cursor", optional := true }] },
  { identity := ident "entry", method := "GET", path := "/views/entry/:slug", params := ["slug"] },
  { identity := ident "run", path := "/jobs" },
  { identity := ident "touch", path := "/touch" }]

/-- A status table by variant tag, as `Http.ErrorStatus.ofTags` builds it. -/
def statusByTag (identity : OperationId) (table : List (String × Nat)) : Http.ErrorStatus :=
  ⟨identity, fun value => do
    let tag ← Http.errorTag value
    match table.lookup tag with
    | some status => pure status
    | none => Validation.fail "response.unknown_domain_error"⟩

def jobStatuses : List (String × Nat) := [("invalid", 422), ("busy", 409), ("rejected", 422)]

def statuses : List Http.ErrorStatus :=
  [statusByTag (ident "run") jobStatuses, statusByTag (ident "legacy") jobStatuses,
   -- A view's policy over `Empty` has no cases; generation drops it.
   statusByTag (ident "catalog") [], statusByTag (ident "entry") []]

def progressSchemas : List (OperationId × WireSchema) :=
  [(ident "run", stage), (ident "touch", .unit), (ident "catalog", .unit)]

def routeJson (route : ClientRoute) : Lean.Json :=
  .mkObj ([("path", .str route.path), ("method", .str route.method), ("maxBodyBytes", .null),
    ("params", Lean.toJson route.params), ("body", .str route.body)] ++
    (if route.queryParams.isEmpty then [] else
      [("queryParams", .arr (route.queryParams.map Http.QueryParameter.toJson).toArray)]))

def manifest : Lean.Json :=
  .mkObj [("operations", .arr (operations.map fun op =>
    let http := match routes.find? (·.identity == op.operation.identity) with
      | some route => routeJson route
      | none => .mkObj [("path", .str op.path), ("method", .str "POST"),
          ("maxBodyBytes", match op.maxBodyBytes with | some cap => Lean.toJson cap | none => .null)]
    let progress := match progressSchemas.lookup op.operation.identity with
      | some schema => if streamsProgress schema then [("progress", schema.toJson)] else []
      | none => []
    (Lean.Json.mkObj (progress ++ [("http", http),
      ("metadata", .mkObj [("title", .str ""), ("description", .str ""),
        ("describePolicy", .str op.describePolicy), ("publish", .null), ("issuesStreamTicket", .bool false)])])).mergeObj
      op.operation.toJson).toArray)]

def spec (codecs : Http.Codecs) : ClientSpec :=
  { operations, codecs, statuses, routes, progressSchemas, manifest, runtime := "./runtime" }

def codecs : Except String Http.Codecs :=
  Http.codecs.mapError fun _ => "contract codec assembly failed"

-- What generation decides, checked before any file is written.
#guard match codecs >>= (render ∘ spec) with
  | .ok files =>
    -- The streaming command binds its progress codec once and decodes every frame with it.
    (files.javascript.splitOn "progress = types.fixture_Stage").length == 2 &&
    (files.javascript.splitOn "decodeProgress: value => progress.decode(value, [])").length == 2 &&
    (files.declarations.splitOn "export type RunProgress = fixture_Stage;").length == 2 &&
    -- `Unit` progress is no stream; `Empty` errors are no error policy (and `never` in TypeScript).
    (files.declarations.splitOn "Progress = null").length == 1 &&
    (files.declarations.splitOn "export type CatalogError = never;").length == 2 &&
    (files.declarations.splitOn "export type EntryError = never;").length == 2 &&
    (files.declarations.splitOn "export type TouchError = never;").length == 2 &&
    (files.javascript.splitOn "statusByTag({ \"invalid\": 422, \"busy\": 409, \"rejected\": 422 })").length == 3 &&
    (files.javascript.splitOn "statusByTag({  })").length == 1 &&
    -- The view's query parameters with their enum spellings, in the operation and the embedded manifest.
    (files.javascript.splitOn "\"enumValues\":[\"open\",\"closed\",\"archived\"]").length == 3 &&
    (files.javascript.splitOn "withOptionalQuery(types.fixture_Catalog_Params, [\"status\", \"featured\", \"cursor\"])").length == 2 &&
    (files.declarations.splitOn "\"versionAhead\"").length == 2
  | .error _ => false

-- A query never streams: a non-`Unit` progress schema on one is refused.
#guard match codecs >>= fun codecs => render { spec codecs with progressSchemas := [(ident "catalog", stage)] } with
  | .error message => message.startsWith "generate.progress_on_query fixture.catalog"
  | .ok _ => false

end ContractCodegenFixture

def main (args : List String) : IO Unit := do
  let [out] := args | throw (IO.userError "usage: lake env lean --run scripts/ContractCodegen.lean OUT")
  let codecs ← IO.ofExcept ContractCodegenFixture.codecs
  Contract.Generate.emit (ContractCodegenFixture.spec codecs) out
  IO.println s!"generated {out}"
