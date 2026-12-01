# Changelog

## Unreleased (0.8.0)

- **Rules carry their failure** (`LeanApi.Core.Rule`): a domain rule is a value, `Rule ε p := Except ε (PLift p)`, written `Rule.check _ .err` under its declared type. `validate` enforces it in an `Op` or a `ReadOp` (`let ⟨h⟩ ← validate r` binds `h : p`); `Rule.error?` reads it anywhere else, such as a browser form. Publication records each `validate` step with its failure. `require`, `ReadOp.require` and the scoped `require p err` syntax are deprecated: they chose the proposition and its error separately at each call site.
- **Typed external work** (`LeanApi.Core.Capability`): `ExternalCap C` declares a capability's request, response, progress, failure and timeout; `External.run C request : Op ε (ExternalOutcome C)` calls it, and the operation handles `.ok`, `.failed`, `.timedOut` and `.cancelled`. It is a `.command` request, so a `ReadOp` cannot call it. Publication allows one call per operation, rejects a write before it (`op.write_before_external`), and generates `f.uses` and `f.Progress`; `Operation` and `Endpoint` carry the progress type and its codec (`Unit` and none by default). `LeanApi.Memory.command` runs such an operation in three phases (snapshot reads, the call answered by a typed `ExternalMock`, then the writes) and also guards the write order and the single call. The native runtime refuses external calls (`external.unsupported`) until THE-288.
- **Gateway identity** (`LeanApi.Core.Principal`): `Subject` is an opaque identity digest with storage and SQL codecs but no `Wire`, `QueryParam` or `PathParam`, so it never arrives as input or leaves in a response. `deriving ExternalPrincipal` on a `private mk ::` structure with `subject : Subject` binds its other `Bool`, `String` and `Option String` fields to the verified claims of the same name. A parameter of such a type (or `Option` of one) is the operation's actor, like a `Principal`.
- **Breaking (test backend):** `LeanApi.Memory.Fault` wraps LeanDB's in-memory faults (`.storage`) and adds operation faults (`.operation code`).
- **`LeanContract` is server-free, and checked** (`scripts/ContractClosure.lean`): `import LeanContract` and every other portable module of the library import only `LeanContract`, `LeanOntology` and Lean's own libraries. Neither LeanAPI, LeanDB (not even `LeanDb.Model`), crypto, SQLite nor sockets can enter. Client generation moved to `LeanContract.Codegen`: `render` maps a portable `ClientSpec` to byte-identical files, with no server type. `LeanContract.Generate` keeps `emitClient` over `PublicOperation` for existing callers, as a thin adapter whose only server import (the pure `LeanApi.Publication.Binding` data) the check pins.
- **`503 storage.version_ahead` is a typed failure:** `Contract.CallFailure.versionAhead` (host kind `versionAhead`) means the server's stored data is newer than its code, so a retry may succeed. It is never a `500` (`storage.corrupt`) or a domain error. On the native `CallError` channel it is the protocol failure `storage.version_ahead` at `503` (`CallError.versionAhead`, recognized by `CallFailure.ofCallError?`). `Fetch.mjs` reads it from the `x-leanapp-error` header (`Envelope.Framework.failure`), from the RPC body, or from a stream's terminal `code`. Without that code, every failure keeps its previous kind and code. `decodeHttpReply` takes the header as an optional fourth argument.
- **Typed command progress in generated clients:** a command with a non-`Unit` progress schema gets a `progress` codec. `call(…, { onProgress, signal })` streams frames, over SSE or NDJSON (`application/x-ndjson`, one `{"event", "data"}` object per line), decoded by that codec. `Unit` progress means no stream, and a query with progress is refused at generation. Cancellation is one failure (`cancelled`, `request.cancelled`) in every case: an abort before the request, while waiting, or mid-stream, and a server's `409 request.cancelled`. No progress is delivered after an abort.
- **Published views in generated clients:** an operation whose error type is `Empty` gets no domain-error policy, and its `Error` is `never`. Optional enum query parameters, order and direction enums, and `v2.` cursor tokens serialize canonically. Cursor tokens are opaque and travel byte-exact. `scripts/check_contract_codegen.mjs` checks all of this against a generated client.
- **`LeanContract.Browser` is internal:** no LeanAPI module imports it, but lean-react's LeanJS bridge compiles and calls it by name, so it is kept and documented rather than deleted.

## 0.7.0

- Typed GET query parameters and enum path parameters are available in generated clients. LeanDB views can use the `OrderDir` and `PageCursor` URL codecs.
- Public queries can opt into HTTP revalidation. Generated view dependencies feed revision-based ETags. SSE supports entity invalidation and typed command progress.
- Public `app%` applications can serve their portable operations on PostgreSQL with `LEANAPP_POSTGRES_URL`. Set `PublicApp.postgresPublicEntities` to expose selected entity revisions over the shared feed. Apps with accounts and native `DbApi` programs use SQLite.
- `DbContractApp` publishes proved `DbApi` routes to LeanContract and negotiates HTML pages with typed preload on the same SQLite reader pool.

## 0.6.0 (2026-11-24)

- **Toolchain:** Lean 4.36.0, including the `Std.Http` socket-read changes first tested on the September nightly. LeanDB, LeanOntology, and LeanCrypto pins match the new toolchain.

- **The property kernel builds on its own** (#1): `LeanApi.Props.Kernel` is every `LeanApi.Props` module except `Bridge`, built as the `LeanProps` library. Its import closure is itself and the toolchain (`scripts/PropsClosure.lean`, checked in CI), so a client such as LeanReact can prove properties of its own state machines without depending on the server. Module names are unchanged; `import LeanApi.Props` still brings in everything.
- **`preserves` accepts transitions that return an output:** for `f : … → α → α × β` (a UI component's `update`, whose output is its commands) it generates `∀ args s' out, N s → f args = (s', out) → N s'`.
- **Fix:** `invariant_cases` reduced the decision outside the goal's context, so a decision that pattern-matches on its arguments failed with `unknown free variable`.

## 0.5.1 (2026-10-10)

- **`app%` stores entities nested under entities** (#6): an entity is part of the api's domain when every name between the api's namespace and the entity is a type, so `Domain.Organization.Membership` and `Domain.AgentRun.Attempt.Lease` are stored beside `Domain.Organization`. They were left out of the schema, and an entity referring to one failed with `failed to synthesize LeanDb.Entity …`. Entities in other namespaces stay out: `Domain.V1.Organization` when `Domain.V1` is a namespace and not a type, and, for an api at the root namespace, the entities of every namespace (`CounterV1.Counter`).
- **Toolchain:** `leanprover/lean4-nightly:nightly-2026-09-26`, until Lean 4.36 ships. Its `Std.Http` no longer parks a thread on every socket read (lean4#15174): Hello World goes from about 1,800 to 6,400 requests per second (Apple M4, 50 keep-alive connections).
- **Requests without a body are faster:** a body declared empty (a GET, say) is no longer read from the stream. Hello World reaches about 8,800 requests per second.
- **Handlers run on reused threads:** the server and `timeout` no longer start a thread per request (`spawnBlocking`). A thread idle for a second exits. Hello World is about 9% faster, and 25% with `timeout` in the stack.
- **`timeout` no longer cancels the handler:** it answers 504 and lets the handler run to completion, so `IO.checkCanceled` does not see the deadline.
- **`ServeConfig.backlog`** sets the listen backlog (default 1,024). macOS caps it at `kern.ipc.somaxconn`, 128 by default.

Thanks to @keithadler for tracing the throughput ceiling (#3).

## 0.1.0 (2026-09-24): first release

LeanAPI is an API server for Lean 4, in the spirit of Express and FastAPI.

- **Routing:** path parameters, typed or not (`/items/{item_id}`, `{id:nat}`); route groups; `404` vs `405` with `Allow`; automatic `HEAD` and `OPTIONS`; conflicting routes rejected at compile time.
- **Requests:** handlers take their inputs as arguments: `Path`, `QueryParam "name"` (new), `QueryParams` (a record), `Header "name"`, cookies, `Body` (JSON or form), multipart. Invalid input is a `422` naming the field.
- **Responses:** JSON, text, `Created` (201 with `Location`), `NoContent`, ETags and conditional requests, cookies. Errors are RFC 9457 `application/problem+json`.
- **Middleware:** `cors`, `accessLog`, `requestId`, `recover`, `timeout`, `rateLimit`, `securityHeaders`, `health`, `trustedProxy`.
- **Auth:** bearer tokens, Basic, session cookies, HS256 JWT, scrypt password hashes.
- **Serving:** `app.listen 3000`, or `app.listenWith state 3000` for in-memory state (new), with graceful shutdown on Ctrl-C and SIGTERM.
- **Examples:** Hello World; path, query and body; middleware, headers and auth, in `examples/starter`. CI checks that each compiles, matches the README, and answers as the README shows.
