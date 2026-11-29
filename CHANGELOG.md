# Changelog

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
