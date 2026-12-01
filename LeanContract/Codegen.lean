import LeanContract.Http
import LeanContract.Route

/-! # Browser client generation, server-free

`render` turns a portable `ClientSpec` (operation descriptions, routes, status policies, progress
schemas and the served manifest) into the four files of a browser client:
`operations.mjs` (codecs derived from each operation's `WireSchema`, accepted by
`defineHttpOperation`), `operations.d.ts`/`.d.mts` (input, output, error and progress types with a
typed `call` overload per operation) and `manifest.json` (the exact `/api/manifest` body, embedded
so a stale bundle is refused with `incompatible`). Rendering is a pure function of the spec, so the
same spec always gives byte-identical files.

This module imports no server code (`scripts/ContractClosure.lean`): any host can describe its
operations as `ClientOperation`s. `LeanContract.Generate` adapts LeanAPI's `PublicOperation`.

Only schema-describable shapes are generated. A codec whose `decode` validates beyond its schema
(a title length, a status name, a cursor token's grammar) is still validated on the server; the
client checks the shape and treats cursor tokens as opaque strings.

What a published operation may carry, and what the client gets:
- **Progress.** A command whose progress schema is not `Unit` (`ExternalCap.Progress`) gets a
  `progress` codec and `decodeProgress`; `call(…, { onProgress, signal })` then streams typed frames
  (SSE or NDJSON) and cancels on abort. A `Unit` progress schema means no stream. A query with a
  progress schema is refused (`generate.progress_on_query`).
- **No domain errors.** An operation whose error type is empty (`Empty`, as every published view)
  gets no error policy: its `Error` type is `never`, and a domain error on the wire is a protocol
  failure.
- **Query parameters.** Declared route parameters (optional ones and closed enums) are emitted as
  `queryParams`; optional ones may be omitted or `null` in the input. -/
namespace Contract.Generate
open Ontology

private def quote (text : String) : String := (Lean.Json.str text).compress

private def identifier (text : String) : String :=
  let cleaned := String.map (fun c => if c.isAlphanum && c.toNat < 128 then c else '_') text
  if cleaned.isEmpty || cleaned.front.isDigit then "_" ++ cleaned else cleaned

private def typeKey (identity : TypeId) : String := s!"{identity.packageName}.{identity.name}"

private def aliasName (identity : TypeId) : String := identifier (typeKey identity)

private def pascal (text : String) : String :=
  match identifier text |>.toList with
  | [] => "Operation"
  | c :: rest => String.ofList (c.toUpper :: rest)

/-- Named schemas in first-visit order; a conflicting body for one identity is an error. -/
private partial def collectNamed (schema : WireSchema) (acc : Array (TypeId × String × WireSchema)) :
    Except String (Array (TypeId × String × WireSchema)) := do
  match schema with
  | .option v | .list v | .array v => collectNamed v acc
  | .product l r | .map l r => collectNamed r (← collectNamed l acc)
  | .record fields | .variant fields =>
    fields.foldlM (fun acc (_, child) => collectNamed child acc) acc
  | .named identity version body =>
    match acc.find? (·.1 == identity) with
    | some (_, priorVersion, prior) =>
      if priorVersion == version && prior == body then pure acc
      else throw s!"generate.conflicting_named_schema {typeKey identity}"
    | none =>
      let acc ← collectNamed body acc
      pure (acc.push (identity, version, body))
  | _ => pure acc

private def isEntityId (version : String) : Bool := version == "entity-id/1"
/-- Decision 15 public forms: bare-integer references and RFC 3339 times. -/
private def isPublicRef (version : String) : Bool := version == "ref/2"
private def isTime (version : String) : Bool := version == "rfc3339/1"
private def isBuiltin (version : String) : Bool := isEntityId version || isPublicRef version || isTime version

/-- JavaScript codec expression over `LeanContract/Codecs.mjs`; named types refer to `types`. -/
private partial def codec (schema : WireSchema) : String :=
  match schema with
  | .unit => "unit"
  | .boolean => "bool"
  | .string => "str"
  | .natural => "nat"
  | .integer => "int"
  | .option v => s!"option({codec v})"
  | .list v | .array v => s!"array({codec v})"
  | .product l r => s!"product({codec l}, {codec r})"
  | .map k v => s!"entries({codec k}, {codec v})"
  | .record fields =>
    "record([" ++ ", ".intercalate (fields.map fun (name, child) => s!"[{quote name}, {codec child}]") ++ "])"
  | .variant cases =>
    "variant([" ++ ", ".intercalate (cases.map fun (tag, child) => s!"[{quote tag}, {codec child}]") ++ "])"
  | .named identity version _ =>
    if isEntityId version then s!"entityId({quote identity.packageName}, {quote identity.name})"
    else if isPublicRef version then s!"refKey({quote identity.packageName}, {quote identity.name})"
    else if isTime version then "time"
    else s!"types.{aliasName identity}"
  | .ref identity => s!"ref(types, {quote (aliasName identity)})"

/-- TypeScript type expression. Options and variants are tagged unions; integers are `bigint`. -/
private partial def tsType (schema : WireSchema) : String :=
  match schema with
  | .unit => "null"
  | .boolean => "boolean"
  | .string => "string"
  | .natural | .integer => "bigint"
  | .option v => s!"Option<{tsType v}>"
  | .list v | .array v => s!"{tsType v}[]"
  | .product l r => s!"[{tsType l}, {tsType r}]"
  | .map k v => s!"[{tsType k}, {tsType v}][]"
  | .record [] => "Record<string, never>"
  | .record fields => "{ " ++ "; ".intercalate (fields.map fun (name, child) => s!"{quote name}: {tsType child}") ++ " }"
  | .variant [] => "never"
  | .variant cases =>
    " | ".intercalate (cases.map fun (tag, child) => s!"\{ tag: {quote tag}; value: {tsType child} }")
  | .named identity _ _ | .ref identity => aliasName identity

/-- A schema-shaped sample, used to evaluate a status policy per variant tag. -/
private partial def sample (schema : WireSchema) : Option Lean.Json :=
  match schema with
  | .unit => some .null
  | .boolean => some (.bool false)
  | .string => some (.str "")
  | .natural => some (JsonWire.tagged "nat" (.str "0"))
  | .integer => some (JsonWire.tagged "int" (.str "0"))
  | .option _ => some (.mkObj [("tag", .str "none")])
  | .list _ | .array _ | .map _ _ => some (.arr #[])
  | .product l r => do pure (.arr #[← sample l, ← sample r])
  | .record fields => do
    let values ← fields.mapM fun (name, child) => do pure (name, ← sample child)
    pure (.mkObj values)
  | .variant ((tag, child) :: _) => do pure (JsonWire.tagged tag (← sample child))
  | .variant [] => none
  | .named identity version body =>
    if isEntityId version then
      some (.mkObj [("type", identity.toJson), ("scope", .str "sample"), ("key", .str "sample")])
    else if isPublicRef version then some (.num ⟨1, 0⟩)
    else if isTime version then some (.str "1970-01-01T00:00:00Z")
    else sample body
  | .ref _ => none

private partial def stripNamed : WireSchema → WireSchema
  | .named _ _ body => stripNamed body
  | schema => schema

/-- A schema with no values (`Empty`): an operation with this error type has no domain errors. -/
def isUninhabited (schema : WireSchema) : Bool := stripNamed schema == .variant []

/-- `Unit` progress is no progress: only a command calling `External.run` streams frames. -/
def streamsProgress (schema : WireSchema) : Bool := stripNamed schema != .unit

/-- One operation as a generated client sees it: its contract description and the HTTP facts the
manifest publishes. Portable: no server type. -/
structure ClientOperation where
  operation : OperationInfo
  /-- The RPC path, used when the operation has no explicit `ClientRoute`. -/
  path : String
  maxBodyBytes : Option Nat := none
  describePolicy : String := ""
  deriving Repr, BEq

/-- An explicit route (DDD-LAPI-05) for a generated operation: method, `/x/:name` template,
the declared path and query parameters, and the body format. Without one, an
operation keeps the milestone-1 RPC form (POST, literal path, request envelope). -/
structure ClientRoute where
  identity : OperationId
  method : String := "POST"
  path : String
  params : List String := []
  body : String := "plain"
  queryParams : List Http.QueryParameter := []

/-- Everything a client generation needs. `manifest` is the exact body the server serves at
`manifestPath`; `runtime` is the import path of the directory holding `Fetch.mjs` and
`Codecs.mjs`, relative to the output directory. -/
structure ClientSpec where
  operations : List ClientOperation
  codecs : Http.Codecs
  statuses : List Http.ErrorStatus := []
  routes : List ClientRoute := []
  progressSchemas : List (OperationId × WireSchema) := []
  manifest : Lean.Json
  manifestPath : String := "/api/manifest"
  runtime : String := "../../engine/LeanContract"

/-- The generated files. -/
structure ClientFiles where
  javascript : String
  declarations : String
  manifest : String
  deriving BEq, Repr

/-- File names and contents, in write order. -/
def ClientFiles.entries (files : ClientFiles) : List (String × String) :=
  [("operations.mjs", files.javascript), ("operations.d.ts", files.declarations),
   ("operations.d.mts", files.declarations), ("manifest.json", files.manifest)]

private def operationName (identity : OperationId) : String :=
  s!"{identity.namespaceName}.{identity.name}"

/-- Statuses per error tag, evaluated through the Lean policy. A policy that needs a decodable
payload beyond the schema sample must be declared with `ErrorStatus.ofTags`. -/
private def errorStatuses (op : ClientOperation) (policy : Http.ErrorStatus) :
    Except String (Option (List (String × Nat)) × Option Nat) := do
  let identity := operationName op.operation.identity
  let evaluate : String → Lean.Json → Except String Nat := fun tag value =>
    match policy.decodeStatus value with
    | .ok status => pure status
    | .error _ => throw s!"generate.status_undecidable {identity} {tag}: \
        declare the table with Contract.Http.ErrorStatus.ofTags"
  match stripNamed op.operation.error with
  | .variant cases =>
    let table ← cases.mapM fun (tag, child) => do
      let payload := (sample child).getD .null
      pure (tag, ← evaluate tag (JsonWire.tagged tag payload))
    pure (some table, none)
  | other =>
    let payload := (sample other).getD .null
    pure (none, some (← evaluate "value" payload))

private structure Emitted where
  key : String
  op : ClientOperation
  statuses : Option (List (String × Nat)) × Option Nat
  route : Option ClientRoute := none
  progress : Option WireSchema := none

private def Emitted.optionalQueryNames (e : Emitted) : List String :=
  (e.route.map (·.queryParams)).getD [] |>.filterMap fun p => if p.optional then some p.name else none

private def operationKeys (ops : List ClientOperation) : List String :=
  ops.map fun op =>
    let name := op.operation.identity.name
    if (ops.filter (·.operation.identity.name == name)).length == 1 then identifier name
    else identifier s!"{op.operation.identity.namespaceName}_{name}"

private def identityLiteral (identity : OperationId) : String :=
  s!"\{ namespace: {quote identity.namespaceName}, name: {quote identity.name}, version: {quote identity.version} }"

private def kindLiteral : OperationKind → String
  | .query => "\"query\""
  | .command => "\"command\""

private def javascript (emitted : List Emitted) (named : Array (TypeId × String × WireSchema))
    (manifest : Lean.Json) (manifestPath runtime : String) : String :=
  let types := named.filter (fun (_, version, _) => !isBuiltin version) |>.toList.map fun (identity, _, body) =>
    s!"types.{aliasName identity} = named({quote (typeKey identity)}, {codec body});"
  let operations := emitted.map fun e =>
    let op := e.op
    let status := match e.statuses with
      | (some table, _) =>
        "statusByTag({ " ++ ", ".intercalate (table.map fun ((tag, status) : String × Nat) => s!"{quote tag}: {status}") ++ " })"
      | (none, some status) => s!"() => {status}"
      | (none, none) => ""
    let errorPolicy := if status.isEmpty then "" else
      s!",\n      decodeError: value => error.decode(value, []), errorStatus: {status}"
    let (progressCodec, progressField, progress) := match e.progress with
      | none => ("", "", "")
      | some schema => (s!", progress = {codec schema}", " progress,",
          ",\n      decodeProgress: value => progress.decode(value, [])")
    let cap := match op.maxBodyBytes with | some cap => toString cap | none => "null"
    let (path, route) := match e.route with
      | some r =>
        let query := if r.queryParams.isEmpty then "" else
          s!" queryParams: {(Lean.Json.arr (r.queryParams.map Http.QueryParameter.toJson).toArray).compress},"
        (r.path, s!" method: {quote r.method}, params: [" ++ ", ".intercalate (r.params.map quote) ++
          s!"], body: {quote r.body}," ++ query)
      | none => (op.path, "")
    let inputCodec := codec op.operation.input
    let inputCodec := if e.optionalQueryNames.isEmpty then inputCodec else
      s!"withOptionalQuery({inputCodec}, [{", ".intercalate (e.optionalQueryNames.map quote)}])"
    s!"  {e.key}: (() => \{
    const input = {inputCodec}, output = {codec op.operation.output}, error = {codec op.operation.error}{progressCodec};
    return defineHttpOperation(\{
      identity: {identityLiteral op.operation.identity}, kind: {kindLiteral op.operation.kind}, path: {quote path},{route}
      maxBodyBytes: {cap}, describePolicy: {quote op.describePolicy}, input, output, error,{progressField}
      encodeInput: value => input.encode(value, []), decodeOutput: value => output.decode(value, []){errorPolicy}{progress},
    });
  })(),"
  "// Generated by LeanContract.Generate from the public manifest. Do not edit; regenerate instead.\n" ++
  s!"import \{ CallFailure, defineHttpOperation, decodeHttpReply, createHttpClient } from {quote (runtime ++ "/Fetch.mjs")};\n" ++
  s!"import \{ unit, bool, str, nat, int, option, array, product, entries, record, withOptionalQuery, variant, entityId, refKey, time, named, ref, statusByTag, canonical } from {quote (runtime ++ "/Codecs.mjs")};\n" ++
  "export { CallFailure, decodeHttpReply, canonical };\n\n" ++
  "export const types = {};\n" ++ "\n".intercalate types ++ "\n" ++
  "Object.freeze(types);\n\n" ++
  s!"export const manifestPath = {quote manifestPath};\n" ++
  s!"export const manifest = Object.freeze({manifest.compress});\n\n" ++
  "export const operations = Object.freeze({\n" ++ "\n".intercalate operations ++ "\n});\n\n" ++
  "// `verify` compares the served manifest with the embedded one before the first request.\n" ++
  "export function createClient({ verify = false, ...options } = {}) {\n" ++
  "  const client = createHttpClient({ ...options, operations: Object.values(operations) });\n" ++
  "  const fetchImpl = options.fetch ?? globalThis.fetch, baseURL = options.baseURL ?? '';\n" ++
  "  let verified = null;\n" ++
  "  async function verifyManifest() {\n" ++
  "    let served;\n" ++
  "    try { served = await (await fetchImpl(`${baseURL}${manifestPath}`, { credentials: 'same-origin', redirect: 'error' })).json(); }\n" ++
  "    catch (cause) { throw new CallFailure('transport', 'manifest.unavailable', cause); }\n" ++
  "    if (canonical(served) !== canonical(manifest))\n" ++
  "      throw new CallFailure('incompatible', 'contract.stale_manifest', { expected: manifest, received: served });\n" ++
  "  }\n" ++
  "  return Object.freeze({\n" ++
  "    manifest, operations, verifyManifest,\n" ++
  "    async call(identity, input, callOptions) {\n" ++
  "      if (verify) await (verified ??= verifyManifest().catch(error => { verified = null; throw error; }));\n" ++
  "      return client.call(identity, input, callOptions);\n" ++
  "    },\n" ++
  "  });\n" ++
  "}\n"

private def declarations (emitted : List Emitted) (named : Array (TypeId × String × WireSchema))
    (codecs : Http.Codecs) : String :=
  let aliases := named.toList.map fun (identity, _, body) =>
    s!"export type {aliasName identity} = {tsType body};"
  let opTypes := emitted.map fun e =>
    let name := pascal e.key
    let error := if e.statuses == (none, none) then "never" else tsType e.op.operation.error
    let input := tsType e.op.operation.input
    let input := if e.optionalQueryNames.isEmpty then input else
      s!"OptionalQueryInput<{input}, {" | ".intercalate (e.optionalQueryNames.map quote)}>"
    s!"export type {name}Input = {input};\n" ++
    s!"export type {name}Output = {tsType e.op.operation.output};\n" ++
    s!"export type {name}Error = {error};" ++
    (e.progress.map (fun schema => s!"\nexport type {name}Progress = {tsType schema};")).getD ""
  let identityType := fun (identity : OperationId) =>
    s!"\{ readonly namespace: {quote identity.namespaceName}; readonly name: {quote identity.name}; readonly version: {quote identity.version} }"
  let opDecls := emitted.map fun e =>
    let name := pascal e.key
    let progress := if e.progress.isSome then s!", {name}Progress" else ""
    s!"  readonly {e.key}: HttpOperation<{identityType e.op.operation.identity}, {name}Input, {name}Output, {name}Error{progress}>;"
  let overloads := emitted.map fun e =>
    let name := pascal e.key
    let options := if e.progress.isSome then s!"CallOptions<{name}Progress>" else "CallOptions"
    s!"  call(identity: {identityType e.op.operation.identity}, input: {name}Input, options?: {options}): Promise<Result<{name}Output, {name}Error>>;"
  "// Generated by LeanContract.Generate from the public manifest. Do not edit; regenerate instead.\n" ++
  "export type Option<T> = { tag: \"none\" } | { tag: \"some\"; value: T };\n" ++
  "export type Result<T, E> = { readonly ok: true; readonly value: T } | { readonly ok: false; readonly error: E };\n" ++
  "export interface Codec<T> { encode(value: T, path?: (string | number)[]): unknown; decode(value: unknown, path?: (string | number)[]): T }\n" ++
  "type OptionalQueryInput<T, K extends keyof T> = Omit<T, K> & { [P in K]?: T[P] | null | undefined };\n" ++
  "export interface QueryParameter { readonly name: string; readonly optional: boolean; readonly enumValues?: readonly string[] }\n" ++
  "export interface HttpOperation<Identity, Input, Output, Error, Progress = never> {\n" ++
  "  readonly identity: Identity; readonly kind: \"query\" | \"command\"; readonly path: string;\n" ++
  "  readonly method: \"GET\" | \"HEAD\" | \"DELETE\" | \"POST\" | \"PUT\" | \"PATCH\"; readonly params: readonly string[]; readonly body: \"envelope\" | \"plain\";\n" ++
  "  readonly queryParams: readonly QueryParameter[];\n" ++
  "  readonly maxBodyBytes: number | null; readonly describePolicy: string;\n" ++
  "  readonly input: Codec<Input>; readonly output: Codec<Output>; readonly error: Codec<Error>;\n" ++
  "  readonly progress?: Codec<Progress>;\n" ++
  "  readonly encodeInput: (input: Input) => unknown; readonly decodeOutput: (value: unknown) => Output;\n" ++
  "  readonly decodeProgress?: (value: unknown) => Progress;\n" ++
  "  readonly decodeError?: (value: unknown) => Error; readonly errorStatus?: (error: Error) => number;\n" ++
  "}\n" ++
  "/** `versionAhead`: `503 storage.version_ahead`, the server's stored data is newer than its code; retry later. */\n" ++
  "export declare class CallFailure extends Error {\n" ++
  "  readonly kind: \"transport\" | \"protocol\" | \"decode\" | \"incompatible\" | \"unauthenticated\" | \"forbidden\" | \"cancelled\" | \"versionAhead\";\n" ++
  "  readonly code: string; readonly detail: unknown;\n" ++
  "}\n" ++
  "export interface CallOptions<Progress = never> { readonly signal?: AbortSignal; readonly onProgress?: [Progress] extends [never] ? never : (progress: Progress) => void }\n" ++
  "export interface ClientOptions { readonly baseURL?: string; readonly fetch?: typeof fetch; readonly verify?: boolean }\n" ++
  "export interface ManifestOperation {\n" ++
  "  readonly namespace: string; readonly name: string; readonly version: string; readonly kind: \"query\" | \"command\";\n" ++
  "  readonly input: unknown; readonly output: unknown; readonly error: unknown; readonly progress?: unknown;\n" ++
  "  readonly http: { readonly path: string; readonly method: string; readonly maxBodyBytes: number | null;\n" ++
  "    readonly params?: unknown; readonly queryParams?: readonly QueryParameter[]; readonly body?: string };\n" ++
  "  readonly metadata: { readonly title: string; readonly description: string; readonly describePolicy: string;\n" ++
  "    readonly publish: { readonly topicField: string; readonly topicPrefix: string; readonly eventName: string; readonly alsoToActorField: string | null } | null;\n" ++
  "    readonly issuesStreamTicket: boolean };\n" ++
  "}\n" ++
  "export interface Manifest { readonly operations: readonly ManifestOperation[] }\n" ++
  s!"export type WireOperationId = {tsType codecs.operationId.schema};\n" ++
  s!"export type WireDecodeErrors = {tsType codecs.errors.schema};\n\n" ++
  "\n".intercalate aliases ++ "\n\n" ++ "\n".intercalate opTypes ++ "\n\n" ++
  "export declare const types: Readonly<Record<string, Codec<unknown>>>;\n" ++
  "export declare const manifestPath: string;\n" ++
  "export declare const manifest: Manifest;\n" ++
  "export declare const operations: {\n" ++ "\n".intercalate opDecls ++ "\n};\n" ++
  "export interface Client {\n" ++ "\n".intercalate overloads ++ "\n" ++
  "  readonly manifest: Manifest; readonly operations: typeof operations;\n" ++
  "  verifyManifest(): Promise<void>;\n" ++
  "}\n" ++
  "export declare function createClient(options?: ClientOptions): Client;\n" ++
  "export declare function decodeHttpReply<Identity, Input, Output, Error, Progress>(operation: HttpOperation<Identity, Input, Output, Error, Progress>, status: number, body: unknown, errorCode?: string | null): Result<Output, Error>;\n" ++
  "export declare function canonical(value: unknown): string;\n"

/-- The progress an operation streams: its declared schema unless it is `Unit`. A query never
streams. -/
private def progressOf (spec : ClientSpec) (op : ClientOperation) : Except String (Option WireSchema) := do
  let some schema := spec.progressSchemas.lookup op.operation.identity | pure none
  if !streamsProgress schema then return none
  if op.operation.kind != .command then
    throw s!"generate.progress_on_query {operationName op.operation.identity}: only a command streams progress"
  return some schema

/-- The client files for `spec`. Pure: equal specs give byte-identical files. -/
def render (spec : ClientSpec) : Except String ClientFiles := do
  let ops := spec.operations
  let keys := operationKeys ops
  let emitted ← (ops.zip keys).mapM fun (op, key) => do
    let statuses ← if isUninhabited op.operation.error then pure (none, none) else
      match spec.statuses.find? (·.identity == op.operation.identity) with
      | some policy => errorStatuses op policy
      | none => pure (none, none)
    let route := spec.routes.find? (·.identity == op.operation.identity)
    let progress ← progressOf spec op
    pure ({ key, op, statuses, route, progress } : Emitted)
  let schemas := ops.flatMap (fun op => [op.operation.input, op.operation.output, op.operation.error]) ++
    [spec.codecs.operationId.schema, spec.codecs.errors.schema] ++ emitted.filterMap (·.progress)
  let named ← schemas.foldlM (fun acc s => collectNamed s acc) #[]
  return {
    javascript := javascript emitted named spec.manifest spec.manifestPath spec.runtime
    declarations := declarations emitted named spec.codecs
    manifest := spec.manifest.compress }

/-- Write the files into `out`, creating it. -/
def ClientFiles.write (files : ClientFiles) (out : System.FilePath) : IO Unit := do
  IO.FS.createDirAll out
  for (name, contents) in files.entries do
    IO.FS.writeFile (out / name) contents

/-- Render `spec` and write it into `out`. -/
def emit (spec : ClientSpec) (out : System.FilePath) : IO Unit := do
  (← IO.ofExcept (render spec)).write out

end Contract.Generate
