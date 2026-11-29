# LeanAPI v0.7: Typed Query Params, View Streaming (SSE), Caching & DbApi Bridge

**Status:** Planned (`v0.6.0` → `v0.7.0`)
**Epic:** [THE-231](https://linear.app/theoric/issue/THE-231/leanapi-v07-typed-query-params-view-streaming-sse-caching-and-dbapi)
**Blocked By:** LeanDB v0.10 ([THE-228](https://linear.app/theoric/issue/THE-228/leandb-v010-portable-views-sql-projections-and-live-entity)) — `LeanDB/docs/views_and_projections_plan.md`
**Master Roadmap:** [leandb_leanreact_views_roadmap.md](../../tsim/docs/leandb_leanreact_views_roadmap.md)
**Downstream Consumers:**
- LeanReact v0.5 ([THE-229](https://linear.app/theoric/issue/THE-229/leanreact-v05-leandb-views-viewtable-playground-workbench-and-ssr)) — `lean-react/docs/LEANDB_VIEWS_AND_PLAYGROUND_PLAN.md`
- TSim Web v3 ([THE-230](https://linear.app/theoric/issue/THE-230/tsim-web-v3-leandb-benchmarks-view-and-interactive-virtual-profiler)) — Benchmarks View & Virtual Profiler Playground

---

## 1. Why LeanAPI Must Change

`LeanAPI v0.6.0` is currently built around entity-ID-addressed CRUD and JSON POST actions over SQLite (`leandb v0.7.1`). Five concrete constraints in the current codebase prevent building fast, cacheable LeanDB views and streaming interactive workbenches (like the TSim Benchmarks table and Playground):

1. **Stale LeanDB pin & SQLite-only `Native` adapter (`lakefile.toml`, `LeanApi/Native/`):** `lakefile.toml` still pins `leandb v0.7.1`, predating `LeanDb.Postgres` (`v0.9.0`), `HasColumnResource`, `Notifier`/`PubSub`, and `LeanDB v0.10` views (`queryPage`, `view%`, `ScaledInt`). `LeanApi/Core/Publish.lean` only scans the legacy `StorageRequest` constructors.
2. **Zero `GET` query-string binding (`LeanApi/Core/Api.lean:175`, `LeanApi/Native/Routes.lean:93-95`, `LeanContract/Fetch.mjs`):**
   - `pathBindable` (`Api.lean:175`) rejects every type except `Ontology.EntityId` (`Ref T`), disallowing closed enums like `/benchmarks/:gpu`.
   - `Routes.lean:93-95` explicitly rejects any `GET` endpoint whose input struct has fields outside the URL path — making `GET /v2/benchmarks?gpu=H200&order=errorBps&dir=asc&cursor=...` impossible without misusing `POST`.
   - `LeanContract/Generate.lean` and `LeanContract/Fetch.mjs` (`checkRoute`, `defineHttpOperation`) only know how to serialize path params and JSON request bodies, not URL query parameters.
3. **Hardcoded `private, no-store` on every response (`LeanApi/Native/Contract.lean:12`):** Public, read-only LeanDB views cannot leverage browser/CDN caching, `ETag` validation, or `304 Not Modified`.
4. **Buffered-only HTTP responses (`LeanApi/Http/Response.lean:15`):** `Response.body : ByteArray` cannot express long-lived Server-Sent Events (`text/event-stream`), blocking both live `LeanDb.Model.Notifier` invalidation feeds (`GET /_lean/events`) and incremental Playground simulation progress (`queued → compiling → executing → profiling → done`).
5. **Two disconnected API worlds (`LeanApi.Core` `app%` vs. `LeanApi.DbApi` `schema%`):** Production proved services like `TSimInterfaces/DbApi.lean` use `LeanApi.DbApi` (`LeanApi/Http/DbEndpoint.lean`) to preserve machine-checked `step_safe`, `prog_denote`, and `noninterference`, while `LeanContract` and `LeanReactServer` only attach to `LeanApi.Core` `app%` apps.

---

## 2. Workstreams & Tickets

```mermaid
flowchart LR
    LDB1["THE-232<br/>LeanDB queryPage"] --> T235["THE-235 (LAPI-V1)<br/>LeanDB v0.10 Bump,<br/>Postgres & Publish"]
    LDB2["THE-233<br/>LeanDB view%"] --> T235
    LDB3["THE-234<br/>ScaledInt + Notifier"] --> T235

    LDB1 --> T236["THE-236 (LAPI-V2)<br/>GET QueryParam, Enum PathParam<br/>& LeanContract Fetch"]
    LDB3 --> T237["THE-237 (LAPI-V3)<br/>CachePolicy (ETag/304)<br/>& SSE Streaming"]
    LDB2 --> T238["THE-238 (LAPI-V4)<br/>DbApi (schema%) -> LeanContract<br/>& PageRoute Bridge"]
```

| Track | Linear Ticket | Summary | Blocked By |
|---|---|---|---|
| **LAPI-V1** | [THE-235](https://linear.app/theoric/issue/THE-235/leanapi-v07-14-bump-leandb-v010-postgres-backend-support-and-view) | Bump `leandb` to `v0.10.0`, add `LeanDb.Postgres.Pool` support in `LeanApi.Native`, publish view `StorageRequest`s | `THE-232`, `THE-233`, `THE-234` |
| **LAPI-V2** | [THE-236](https://linear.app/theoric/issue/THE-236/leanapi-v07-24-typed-get-queryparam-binding-enum-pathparams-and) | Typed `GET` `QueryParam` binding, closed-enum `PathParam` & `LeanContract` JS client generation | `THE-232` |
| **LAPI-V3** | [THE-237](https://linear.app/theoric/issue/THE-237/leanapi-v07-34-http-cachepolicy-etag-304-and-sse-streaming-for-live) | Per-endpoint `CachePolicy` (`ETag`/`304`) & SSE streaming for live entity invalidation and command progress | `THE-234` |
| **LAPI-V4** | [THE-238](https://linear.app/theoric/issue/THE-238/leanapi-v07-44-dbapi-schemapercent-to-leancontract-and-pageroute) | `LeanApi.DbApi` (`schema%`) → `LeanContract` & `PageRoute` interop bridge | `THE-233` |

---

## 3. Detailed Technical Design

### LAPI-V1 — LeanDB v0.10 Upgrade, Postgres Backend & View Publication ([THE-235](https://linear.app/theoric/issue/THE-235/leanapi-v07-14-bump-leandb-v010-postgres-backend-support-and-view))

- **`lakefile.toml`:** Bump `leandb` from `v0.7.1` → `v0.10.0`.
- **`LeanApi/Native/NativeStorage.lean`, `LeanApi/Native/App.lean`, `LeanApi/Native/Runtime.lean`:**
  - Generalize the SQLite-specific `DbConns` wrapper to a backend sum (`DbBackend.sqlite DbConns | DbBackend.postgres LeanDb.Postgres.Pool`) behind the existing `runRequest` boundary so apps switch between SQLite (local/CI) and Postgres (production) purely via runtime config.
  - Thread `LeanDb.Model.Notifier` / `LeanDb.Postgres.Listener` handles through `Native.Runtime` for SSE invalidation (`THE-237`).
- **`LeanApi/Core/Publish.lean`:**
  - Update `scanNodes` and `Requirements` to handle `StorageRequest.queryPage`, `queryCount`, `queryDistinct`, and `view%` queries.
  - Preserve exact static tracking of `readEntities` and `writeEntities` (plus `HasColumnResource` checks) so generated `LeanContract` metadata knows which entities invalidate each view endpoint.

---

### LAPI-V2 — Typed `GET` `QueryParam`, Enum `PathParam` & `LeanContract` Client ([THE-236](https://linear.app/theoric/issue/THE-236/leanapi-v07-24-typed-get-queryparam-binding-enum-pathparams-and))

#### 1. Typeclasses (`LeanApi/Core/Api.lean`)
- Replace the hardcoded `EntityId`-only `pathBindable` check (`Api.lean:175`) with:
  ```lean
  class PathParam (α : Type) where
    encodePath : α → String
    decodePath : String → Except String α

  class QueryParam (α : Type) where
    encodeQuery : α → Option String
    decodeQuery : Option String → Except String α
    isOptional  : Bool := false
    enumValues? : Option (List String) := none
  ```
- Provide instances for `Ontology.EntityId`, closed finite enums (`deriving Domain`), `Nat`, `Int`, `Bool`, `String`, `OrderDir`, `PageCursor`, and `Option α` (`isOptional := true`).
- **Explicit negative security invariant:** `Password`, `PasswordHash`, `Email`, and secret wrappers MUST NOT have `PathParam` or `QueryParam` instances so sensitive values can never appear in URLs or server access logs (enforced by compile-time negative fixture in `fixtures/`).

#### 2. Native Route Binding (`LeanApi/Native/Routes.lean`)
- Replace the rejection of non-path input fields on `GET` (`Routes.lean:93-95`) with structured `queryFields : List QueryFieldBinding` on `RouteBinding`:
  - Every field in a `GET` endpoint's input struct `I` must be bound either by a path segment (`PathParam`) or by a query parameter (`QueryParam`).
  - Parse query parameters from `req.query`, applying `Option α` defaults when absent, and returning deterministic `400 Bad Request` problem payloads when a required query param is missing or an enum/int value fails validation.
  - Reject duplicate/malformed query values predictably.

#### 3. Contract Generation & Browser Fetch (`LeanContract/Generate.lean`, `LeanContract/Fetch.mjs`)
- Extend generated contract operation specs with `queryParams: [{ name, optional, enumValues? }]`.
- Update `checkRoute` and `defineHttpOperation` in `LeanContract/Fetch.mjs`:
  - For `GET` / `HEAD` / `DELETE`, serialize non-path fields into `URLSearchParams` (omitting `null`/`undefined` optional fields, preserving deterministic key ordering for HTTP/client cache keys).
  - Keep `POST` / `PUT` / `PATCH` JSON body serialization untouched (while still allowing optional query params if declared).

---

### LAPI-V3 — Per-Endpoint `CachePolicy` (`ETag`/`304`) & SSE Streaming ([THE-237](https://linear.app/theoric/issue/THE-237/leanapi-v07-34-http-cachepolicy-etag-304-and-sse-streaming-for-live))

#### 1. Declarative `CachePolicy` (`LeanApi/Core/Op.lean`, `LeanApi/Native/Contract.lean`)
```lean
inductive CachePolicy where
  | privateNoStore
  | publicRevalidate (maxAgeSec : Nat) (staleWhileRevalidateSec : Nat := 60)
  | publicETag (maxAgeSec : Nat := 0)
```
- Default remains `.privateNoStore` for every authenticated or mutating endpoint (preserving `Contract.lean:12` safety by default).
- Public read-only endpoints opting into `.publicETag` compute a weak ETag from `(operationId, canonicalQuery, entityRevisions)` using `LeanDB v0.10`'s monotonic revision counters (`THE-234`). If `If-None-Match` matches, reply `304 Not Modified` with empty body before running the full SQL projection.
- Compile-time guard: an endpoint that requires an authenticated principal (`actor ≠ anonymous`) cannot declare `.publicRevalidate` or `.publicETag`.

#### 2. Streaming HTTP Responses & SSE (`LeanApi/Http/Response.lean`, `LeanApi/Http/Listen.lean`)
- Extend `LeanApi.Http.Response` with a streaming body variant:
  ```lean
  inductive ResponseBody where
    | bytes (data : ByteArray)
    | sse (stream : (SseEvent → IO Bool) → IO Unit)
  ```
  where returning `false` from the sink signals client disconnect so the producer releases subscriptions / worker handles immediately.
- Emit proper `Content-Type: text/event-stream`, `Cache-Control: no-cache`, `Connection: keep-alive`, `X-Accel-Buffering: no`, and periodic `: keepalive\n\n` heartbeats (every 15s).

#### 3. Two First-Class SSE Streams
1. **Live Entity Invalidation Feed (`GET /_lean/events?entities=Benchmark,PlaygroundRun`):**
   - Subscribes to `LeanDb.Model.Notifier` (`THE-234`), checks that each requested entity is readable by the caller (public or authorized actor), and streams `event: invalidate\ndata: {"entity":"Benchmark","revision":42}\n\n`.
   - Zero row data on the wire; `LeanReact` (`THE-242`) uses this event to bump `entityVersions` and trigger scoped revalidation.
2. **Typed Command Progress Streams (`LeanApi/Core/Op.lean`, `LeanContract/Fetch.mjs`):**
   - Command endpoints may declare an optional `Progress : Type` (`deriving Domain`) alongside output `O`.
   - When the client sends `Accept: text/event-stream` (via `LeanReact` `useCommand`, `THE-241`), the server streams `event: progress` frames (`queued` → `compiling` → `executing` → `profiling`) followed by a terminal `event: result` (`O`) or `event: error` (`E`). Plain `Accept: application/json` continues returning the final buffered JSON response for CLI/SDK callers!

---

### LAPI-V4 — `LeanApi.DbApi` (`schema%`) → `LeanContract` & `PageRoute` Bridge ([THE-238](https://linear.app/theoric/issue/THE-238/leanapi-v07-44-dbapi-schemapercent-to-leancontract-and-pageroute))

Today `TSimInterfaces/DbApi.lean` defines all customer endpoints via `LeanApi.DbApi ApiSchema` (`LeanApi/Http/DbEndpoint.lean`) so the entire backend retains machine-checked `Api.step_safe`, `prog_denote`, and `Api.noninterference`. We must **never** force TSim to weaken those proofs or duplicate `ApiSchema` into `LeanDb.Model`.

#### New Module: `LeanApi/Http/DbContract.lean`
- **Operation Descriptor Extraction:** Attach lightweight metadata to `DbEndpoint` routes (operation id, `PathParam` / `QueryParam` schema, `CachePolicy`, `readEntities`, `writeEntities`) and emit the exact same `LeanContract` descriptor + JS client stubs (`LeanContract/Fetch.mjs`) that `LeanApi.Core` produces.
- **`PageRoute` Content Negotiation on `DbApi.service`:** Allow a `DbApi` router to mount HTML `PageRoute` handlers when `Accept` prefers `text/html` (while API JSON routes remain unaffected), and expose an in-process typed read runner (`runPreload : Read s ρ → IO (Except DbFault ρ)`) over the same reader pool so `LeanReactServer` (`THE-242`) can embed SSR bootstrap payloads without an HTTP self-loop.
- **Proof Preservation:** `DbApi.toApi`, `step_safe`, `prog_denote`, and `noninterference` in `LeanApi/Http/DbEndpoint.lean` remain completely unchanged; add a test fixture modeled on `TSimInterfaces/DbApi.lean` confirming zero axiom/proof regressions.

---

## 4. Verification & Release Gate (`LeanAPI v0.7.0`)

1. **Lean tests (`TestsCore`, `TestsNative`):**
   - `QueryParam` + `PathParam` round-trip tests, `400` invalid-enum/missing-required tests, and negative compile-time test rejecting `PasswordHash`/`Email` in `GET` query params.
   - `CachePolicy` tests verifying `ETag` generation, `304 Not Modified` short-circuiting, and compile-time rejection of public caching on authenticated routes.
   - SSE unit & integration tests for both `/_lean/events` invalidation delivery and typed command progress + client-abort teardown.
   - `DbApi` bridge fixture verifying `LeanContract` emission, `Accept: text/html` negotiation, and preserved `step_safe`/`prog_denote`/`noninterference`.
2. **JS contract tests (`LeanContract/Fetch.mjs`):**
   - `GET` query serialization (including optional skipping and deterministic key order), `AbortSignal` cancellation, and SSE progress stream parsing.
3. **Zero regressions** across existing `leanapi` test suites and `examples/` (`library`, `partiful`, `post`).
