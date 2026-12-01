# The canonical LeanAPI surface (v0.8)

LeanAPI has one authoring path per concern (golden spec law L5, §4.2). Every other surface is
either deprecated, kept only as the proved bridge, or internal: a dependency of the canonical
path, not something an application starts from. Agents and new code never add features to a
deprecated surface.

## Path A: canonical

Author with `LeanApi.Core` and serve with `LeanApi.Native`:

```lean
import LeanDb.Model
import LeanApi.Core
open LeanDb.Model LeanApi.Core

view% SavedUserRun from UserRun where
  fields := [id, hardware, source, output, createdAt]
  principal := owner
  page := .byId

def SimulateKernel (viewer : Viewer) (draft : RunDraft) : Op SimError SimReceipt := …

def api : Api := [
  publish .public        "/views/benchmarks"     VerifiedBenchmarks,
  publish .public        "/views/kernel/:kernel" KernelDetail (cache := .publicRevalidate 300),
  publish .ownerOnly     "/views/run/:id"        SavedUserRun,
  post    .authenticated "/runs"                 SimulateKernel (uses := [SimEngine]),
  post    .authenticated "/tos"                  AcceptTos]
```

```lean
import LeanApi.Native

app% server where
  authentication := gateway Viewer      -- or `P with C` (sessions), or omit (no accounts)
  api := api

def main (args : List String) : IO UInt32 := server.main args
```

| Concern | Canonical |
|---|---|
| Umbrella | `import LeanApi.Core` (portable: `scripts/CoreClosure.lean`) and `import LeanApi.Native` |
| Operations | `Op ε α`, `ReadOp ε α` (`Core/Op`), storage through LeanDB's `DB`/`Query` |
| Rules | `Rule ε p`, `Rule.check`, `validate` (`Core/Rule`); `require` is deprecated |
| Actors | `Principal` (`deriving Principal`, sessions) and `ExternalPrincipal` (`deriving ExternalPrincipal`, gateway) |
| External work | `ExternalCap`, `External.run` (`Core/Capability`); the app supplies `ExternalImpl C` (`Native/External`, never in the spec), bound by `app%`, which fails to compile without one; three phases on SQLite and PostgreSQL |
| Publishing | `def api : Api := [...]` (`Core/Api`): `publish <audience> "/p" View`, `post <audience> "/p" op`, `get <audience> "/p" readOp` |
| Views | `view%` (LeanDB v0.11) published 1-to-1 with `publish`; `getQuery` stays for reads that are not views |
| URL codecs | `PathParam`, `QueryParam` (`Core/UrlParam`): closed enums by name, `PageCursor` as `v2.` tokens (`v1.` still decode), defaulted fields optional |
| Serving | `app%` (`Native/App`): schema and migration gate, routes, sessions or gateway identity; `Name.main` serves on SQLite, or on PostgreSQL with `LEANAPP_POSTGRES_URL` (`Native/PostgresApp`) |
| In-memory runs | `LeanApi.Memory` (`Core/Memory`) |

### Audiences

`Audience` is `.public`, `.authenticated` or `.ownerOnly`. These rules are checked when the api
compiles, except the `app%` one, which is checked when the app compiles:

| Condition | Compile error |
|---|---|
| `.public` on a view with `principal :=` (or `.authenticated` on one) | `X is principal-scoped (principal := owner); publish it .ownerOnly` |
| `.ownerOnly` on a view without `principal :=` | `X has no owner column; use .public or .authenticated` |
| `.public` on an operation that takes an actor, or `.authenticated` on one that takes none (or an `Option` actor) | `audience mismatch: …`, naming the parameter |
| `.ownerOnly` on an operation | it publishes principal-scoped views only |
| `.authenticated`/`.ownerOnly` in an app with no `authentication :=` | reported at `app%` |
| `(cache := …)` on an audience other than `.public`, or on a `post` | `private responses are never cached` / `a command's response is never cached` |
| a `post` whose writes hit a `.readOnly` partition (`partition% … (published := .readOnly)`) | `f writes P.T; partition P is read-only for published operations` |
| `(uses := […])` differs from the operation's `f.uses` | `does not declare (uses := [C])`, or names the missing or extra capability |
| a `:p` segment that is not a field of `X.Key`/`X.Params` | the path-parameter error |

The plain `post "/p" f`, `get "/p" f` and `getQuery "/p" f` entries keep their v0.7 meaning (no
audience; the read-only partition guard still applies to every `post`).

### What `publish <audience> "/path" X` generates

* `X.published`: the view's read, a `ReadOp Empty Output` whose input is `X.Params` (`.cursor`)
  or `X.Key` (`.byId`/`.byKey`) itself. For `.ownerOnly` it takes the actor and passes its
  `ExternalPrincipal.subject` (or `Principal.id`) as the view's owner argument. Its operation
  identity is the view's name.
* `api.X : Endpoint X.Params Empty (PageResult X)` for a `.cursor` view, and
  `api.X : <path fields> → Endpoint X.Key Empty (Option X)` for `.byId`/`.byKey`
  (`api.X.endpoint` is the unbound route).
* The fields not bound by the path are query parameters, by name. Fields with a default
  (`order`, `dir`, `limit`) and `Option` fields may be omitted. A bad value, an unknown
  parameter or a malformed cursor is a decode error (`400`), never a domain error.
* Caching: `.publicETag` for `.public` unless `(cache := …)` says otherwise, `.privateNoStore`
  for every other audience. The ETag validator and the invalidation feed cover the view's base
  entity and its joined entities (`readEntities`).

### Storage faults

A stored row that fails to decode is `500 storage.corrupt`. A `deriving Versioned` value whose
tag a newer binary wrote (`LeanDb.DbFault.isVersionAhead`) is `503 storage.version_ahead` with
`retry-after: 1`: this process is behind, the data is not corrupt.

### Gateway identity

`app% Name where authentication := gateway Viewer api := api` keeps no password or session
table. The gateway forwards a shared secret, the user id and the verified claims as headers;
`GatewayConfig { secret, secretHeader, subjectHeader, claimHeaders }` is runtime configuration
(`LEANAPP_GATEWAY_SECRET` overrides the secret). The `Subject` is `Tokens.digest userId`. A
request with no gateway headers is anonymous; a wrong secret or malformed identity is `401`. An
empty secret verifies nothing (fail closed).

### External work

```lean
-- impl/: the implementation, never in the spec.
instance : ExternalImpl SimEngine where
  run draft progress := do
    discard <| progress.emit .compiling
    if ← progress.isCancelled then return .cancelled
    …
```

A command that calls `External.run C` runs in three phases (`Native/External`): its reads in one
snapshot up to the call (no writer admission; actor resolution included), the call outside any
transaction (progress frames, `.timedOut` after `ExternalCap.timeoutMs`, `.cancelled` when the
client disconnects), then the rest under writer admission with `Clock.now` sampled there. Reads
before the call come from the snapshot. `Accept: text/event-stream` or `application/x-ndjson`
streams `progress` frames and one terminal `result`/`error` frame (`{status, body, code?}`, as
`Fetch.mjs` reads them); anything else gets one buffered reply. `app%` fails to compile when an
operation uses a capability with no `ExternalImpl` instance in scope.

## Surface B: the proved bridge (kept)

`LeanApi.DbApi` (`Http/DbEndpoint`, `Http/DbContract`) carries machine-checked properties
(`Api.step_safe`, noninterference) for apps that need them. It is kept as the proved bridge to
Path A, not as a place to start a new app, and gets no new features.

## Surface C: deprecated

| Module | Status |
|---|---|
| `LeanApi.Api σ`, `api!` (`Http/Endpoint`) | deprecated for new code; kept for existing apps and as Surface B's foundation |
| `Http/Typed` (`Stack.ofStages`) | `@[deprecated]` |
| `Http/OpenApi` (`Router.openApi`, `docsRoutes`) | `@[deprecated]`: the served manifest (`GET /api/manifest`) and `LeanContract.Generate` describe `app%` routes |
| `Http/Multipart` (`Extract.multipart`) | `@[deprecated]` |
| `Http/Listen` (`Api.listen`, `Api.listenWith`) | `@[deprecated]`: `app%` apps serve with `Name.main` |
| `Http/DbProblem` | deprecated for new code; kept while Surface B answers with its defaults |
| `Publication/Policy`, `Publication/Testing` | `@[deprecated]`: audiences and `Rule`s replace binding policies; `LeanApi.Memory` replaces the ACL matrix |

All of them are removed in the minor release after 0.8.

## Internal

Dependencies of the canonical path, not authoring surfaces:

* `LeanApi.lean`: the HTTP toolkit umbrella. It imports none of `LeanApi.Core`,
  `LeanApi.Native` or `LeanApi.Publication`.
* `Http/{Request,Response,Stream,Router,Extract,Middleware,Idempotency,Features,Cache,Invalidation,Endpoint,DbEndpoint}`
* `Auth/*`, `Runtime/{Server,Blocking}`
* `Publication/{Application,Binding,Module,Context,Capability,Channel}`
* `Native/{Contract,Execution,Runtime,Routes,Gateway,…}`: `TrustedAdapter.*` and `route_binding%`
  are for the runtime and tests, not app code.
* Proof kernel: `Props/*`, `Proofs/Scoped`, `Storage/Bounds` (kept for Surface B).
