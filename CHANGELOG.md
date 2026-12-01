# Changelog

## Unreleased (0.8.0)

- **Rules carry their failure** (`LeanApi.Core.Rule`): a domain rule is a value, `Rule ε p := Except ε (PLift p)`, written `Rule.check _ .err` under its declared type. `validate` enforces it in an `Op` or a `ReadOp` (`let ⟨h⟩ ← validate r` binds `h : p`); `Rule.error?` reads it anywhere else, such as a browser form. Publication records each `validate` step with its failure. `require`, `ReadOp.require` and the scoped `require p err` syntax are deprecated: they chose the proposition and its error separately at each call site.
- **Typed external work** (`LeanApi.Core.Capability`): `ExternalCap C` declares a capability's request, response, progress, failure and timeout; `External.run C request : Op ε (ExternalOutcome C)` calls it, and the operation handles `.ok`, `.failed`, `.timedOut` and `.cancelled`. It is a `.command` request, so a `ReadOp` cannot call it. Publication allows one call per operation, rejects a write before it (`op.write_before_external`), and generates `f.uses` and `f.Progress`; `Operation` and `Endpoint` carry the progress type and its codec (`Unit` and none by default). `LeanApi.Memory.command` runs such an operation in three phases (snapshot reads, the call answered by a typed `ExternalMock`, then the writes) and also guards the write order and the single call. The native runtime refuses external calls (`external.unsupported`) until THE-288.
- **Gateway identity** (`LeanApi.Core.Principal`): `Subject` is an opaque identity digest with storage and SQL codecs but no `Wire`, `QueryParam` or `PathParam`, so it never arrives as input or leaves in a response. `deriving ExternalPrincipal` on a `private mk ::` structure with `subject : Subject` binds its other `Bool`, `String` and `Option String` fields to the verified claims of the same name. A parameter of such a type (or `Option` of one) is the operation's actor, like a `Principal`.
- **Breaking (test backend):** `LeanApi.Memory.Fault` wraps LeanDB's in-memory faults (`.storage`) and adds operation faults (`.operation code`).
- **PostgreSQL runtime parity** (`LeanApi.Native.Postgres`, `LeanApi.Native.PostgresApp`): every `app%` route now carries a PostgreSQL endpoint, apps with accounts included. Queries resolve their actor (`SignedIn`, `Option SignedIn`, none) and run their flow in one read-only snapshot; commands run actor resolution (Origin and CSRF for a cookie mutation), the flow and its revision notifications in one transaction that any typed failure aborts. Sign-up and sign-in prepare their KDF work before the transaction under `KDFGate`, with the dummy hash for an unknown account (the same work as a wrong password), rotate the presented session, insert the session row in the transaction, and send cookies or the token-mode body only after commit. Session storage gains portable programs (`Auth.Storage.sessionFind`, `liveProgram`, `revokeProgram`, `startSessionProgram`), and `ActorContext.resolveProgram` resolves actors on PostgreSQL (a dictionary without one fails closed). `view%` v2 (joins, `derived`, `where`, `principal`, `.byId`/`.byKey`, `prune`) and `partition%` run unchanged. A read that meets a `deriving Versioned` value written by a newer binary answers `503 storage.version_ahead` with `Retry-After`, never `500 storage.corrupt`. External calls still fail closed (`external.unsupported`, THE-288).
- **Serving on PostgreSQL:** `NativeApp.mainPostgres` / `PublicApp.mainPostgres` serve on PostgreSQL when `LEANAPP_POSTGRES_URL` is set and on SQLite otherwise; `servePostgres`, `withPostgres` (in-process) and `NativeApp.postgresAppHandler` are the building blocks. `PostgresConfig` maps the model onto PostgreSQL: the server's schema, the partition placement (`Database.partitionSchemas`), read-only partitions (optionally verified through a read-only role, `readOnlyUrl`, that never creates or alters them), and the entity revisions observable on `/_lean/events` (`publicEntities`, and `authenticatedEntities` for a live session). Startup verifies every partition in its own PostgreSQL schema; shutdown drains the transport, the request pool, the SSE producers, the invalidation feed and the connection pool (`drainPostgresPool`).
- **SSE streams have their own bounded pool** (RS-7, RS-8): `Http.SsePool` admits at most `LEANAPI_MAX_SSE_STREAMS` (default 64) producers and refuses the next with `503` and `Retry-After` before its response starts, instead of a `200` whose producer never ran. Each stream has a reserved thread for its cleanup, which wakes a producer blocked on external data when the client disconnects; the cleanup runs exactly once, and the stream's slot is released after both. `SseStream.start` reports the refusal; `SseStream.toStd` keeps its type.
- **Constant-time secrets in native authentication** (AU-4): prepared passwords, stored hashes and CSRF digests are compared with `LeanApi.secureEq`.
- **Fix:** `scripts/check_private_escapes.sh` no longer flags `open Std.Http.Internal` (the HTTP test transport); `LeanApi.Internal` and any `LeanApi.….Internal` namespace are still refused outside the framework.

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
