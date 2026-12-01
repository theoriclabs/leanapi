# Runtime and auth audit (THE-284 / LAPI-1)

Scope: `LeanApi/Runtime/{Blocking,Server,TestClient}.lean` and
`LeanApi/Auth/{Basic,Jwt,Tokens}.lean`, base `main` @ 563d7f3 (v0.7.0, Lean
v4.36.0). File:line references are to the **pre-fix** sources on `main`. Tests
live in `tests/LeanApiTests/BlockingPool.lean` (BP) and
`tests/LeanApiTests/JwtSecurity.lean` (JS) and are run by `lake exe leanapi_tests`.
Test names below are `section › check`.

Severity: **High**, an attacker or ordinary load can take the server down;
**Medium**, a security or availability weakness that needs a specific setup;
**Low**, defence in depth or a latent hazard; **Info**, a fact recorded, with
no defect.

## Findings

### Runtime: blocking pool (`LeanApi/Runtime/Blocking.lean`)

| ID | Sev | Where (pre-fix) | Finding | Fix | Covered by |
|----|-----|-----------------|---------|-----|------------|
| RB-1 | High | `Blocking.lean:198-207` | `Threads.spawn` started a new `.dedicated` OS thread whenever no thread was idle, with no upper bound. The server runs every request there, so slow handlers or a burst of requests grow the thread count without limit, until thread or memory exhaustion. | `Threads` now has `maxThreads` (default 128) and `maxQueued` (default 1024). `live`, `active`, the idle list, the FIFO `queue`, the `tryAdmit` jobs in flight (`edge`) and the pool's thread ids are tracked under one mutex. A thread takes the next queued job before it goes idle. `live` counts a thread from admission until the thread exits, keep-alive included, so it never passes `maxThreads`. | BP `saturation under concurrent trySpawn` (200 concurrent submissions from 10 tasks: exactly 8 active, 16 queued and 176 busy; `liveCount` sampled every 1 ms stays ≤ 8; each job returns its own value; counters return to 0) |
| RB-2 | High | `Blocking.lean:198`, `Server.lean:76-79,90,102` | The pool admitted everything, so overload had no feedback: no admission result and no 503. | New `Threads.trySpawn : BaseIO (Except SubmitError (Task …))` (an idle thread, else a new thread, else the queue, else `.busy`; `.stopped` after shutdown), `trySpawnBlocking`, and the edge's `Threads.tryAdmit limit` (see RS-1). | BP `saturation…`, `keep-alive and metrics › trySpawnBlocking` |
| RB-3 | High (design) | n/a (would arrive with any cap) | **Nesting hazard.** Each request runs on a pool thread. `Middleware.timeout` (`Http/Middleware.lean:215`) spawns the inner app and waits for it, and handlers and SSE spawn more work. With a hard cap and a queue, N requests can hold every thread while their nested jobs sit in the queue: a deadlock. With `timeout` it shows as spurious 504s; without it, the requests hang. | Two mechanisms (see "Design: nesting"). (1) **Caller-runs:** when the pool is saturated, a legacy `spawn` called *from one of the pool's own threads* runs the job inline on that thread. A pool thread therefore never waits on a queued job it spawned. (2) **Edge reserve:** HTTP admission is capped at `edgeLimit` = maxThreads − maxThreads/4 (96 of 128), and never queues, so 32 threads stay free for nested and SSE work. | BP `nested spawn on a saturated pool runs on the caller` (2 threads, 2 parents, 3 levels of nesting, all complete, `callerRuns ≥ 2`). BP `edge admission with nested spawns (no deadlock)`: edge saturated at 3 of 4, each admitted job nests 2 levels; all complete with the right values; the reserve thread serves other work; live ≤ 4. The same holds with limit = maxThreads (no reserve). All waits are bounded, and the test `main` exits explicitly, so a regression fails instead of hanging. Mutation check: with caller-runs disabled, these sections fail (see "Verification"). |
| RB-4 | Medium | `Blocking.lean:198-210` | The behaviour of legacy `spawn` under a cap was undefined. A silently dropped job would surface only as "blocking job was dropped", or never. | Documented semantics of `Threads.spawn`: (a) idle thread, (b) new thread under `maxThreads`, (c) inline, if the caller is one of this pool's threads, (d) queue, if fewer than `maxQueued` wait, (e) otherwise a task that is **already resolved** to `IO.userError "blocking pool saturated: …"`. After `shutdown`: `"blocking pool stopped"`, except on the pool's own threads, which run inline so that draining work can finish. It never starts a thread past the cap, and never drops a job silently. | BP `legacy spawn when saturated` (the 5th spawn on a 2+2 pool resolves at once with the error; queued jobs run in FIFO order). BP `saturation… › spawn after shutdown resolves to an error` |
| RB-5 | Medium | `Blocking.lean:212-218`; `Server.lean:150` | The only shutdown was `releaseIdle`. There was no way to stop admitting, and no wait for jobs that outlive their connection (an app past its `timeout`, SSE cleanup). | `Threads.shutdown` stops admitting and ends idle threads; running and queued jobs still finish, and each thread then exits. Also `awaitQuiescent`, `awaitTermination`, and `drain (timeoutMs) (stopAdmitting := true)`. `releaseIdle` keeps its meaning. | BP `shutdown drains running and queued jobs` (`.stopped` while draining; the running job and 2 queued ones complete in order; `drain` returns true; live 0) |
| RB-6 | Low | `Blocking.lean:220-221` | The only metric was `idleCount`. | `stats` (`Threads.Stats`: live, active, idle, queued, edgeActive, maxThreads, maxQueued, stopped, started, rejected, callerRuns), plus `liveCount`, `activeCount`, `queuedCount`, `edgeCount` and `isStopped`. A thread updates the counters before it resolves the caller's task, so they are settled when the caller sees the result. | BP sections assert exact counter values |
| RB-7 | Low | `Blocking.lean:226` | The process-wide pool could not be sized. | `blockingThreads` reads `LEANAPI_MAX_BLOCKING_THREADS` / `LEANAPI_MAX_BLOCKING_QUEUE` once at startup (defaults 128 / 1024). It is not a `ServeConfig` field: the pool is a process-wide `initialize` that exists before `serve` runs, and `spawnBlocking` callers (middleware, SSE, examples) cannot see a `ServeConfig`. | BP `keep-alive and metrics › process-wide pool bounds` |
| RB-8 | Info | `Blocking.lean:23-104` | `Worker` / `Pool` (the SQLite writer) were already bounded (`capacity` → `.busy`). | Unchanged. | existing `blocking worker queue` |

### Runtime: HTTP edge (`LeanApi/Runtime/Server.lean`, `TestClient.lean`)

| ID | Sev | Where (pre-fix) | Finding | Fix | Covered by |
|----|-----|-----------------|---------|-----|------------|
| RS-1 | High | `Server.lean:76-79,90,102` | Every request was spawned unconditionally (`runBlocking` → `spawnBlocking`). | `Service.handlerOn (threads) (maxInFlight?) (log)` admits through `runAdmitted` → `Threads.tryAdmit`. `.busy` and `.stopped` answer **503** problem+json with **`Retry-After: 1`** (`busyResponse`). `Service.handler` keeps its signature and uses `blockingThreads` with the default limit. `runBlocking` keeps its signature and behaviour. `ServeConfig.maxInFlightRequests : Option Nat := none` sets the limit (default `edgeLimit`, 96). | BP `HTTP edge: 503 when the pool cannot take the request` (over the in-flight limit; no free thread with edge slots to spare; pool stopped; HEAD; admitted again after release) |
| RS-2 | Low | `Server.lean:95-98` | The body was read before admission was known, so a saturated server still read up to `bodyLimit` bytes per refused request. | `Threads.admissible` pre-check before reading the body (racy by design; the real admission follows). | BP `HTTP edge… › a request with a body is refused before it is read` |
| RS-3 | Low | `Server.lean:65-72` | `readLimited`: the size check already ran **before** concatenation, and chunked bodies without `Content-Length` were bounded (both verified). But `acc ++ chunk` copies the accumulator whenever it is shared, which is quadratic in the chunk count. | Chunks are kept in an `Array`, the running size is checked before keeping a chunk, and the bytes are copied once into a buffer of the right capacity. Linear. | BP `HTTP edge: transport limits › 40 one-byte chunks: read whole`, `41 one-byte chunks: 413`; existing `Http › chunked over limit 413` |
| RS-4 | Medium | `Server.lean:116` | Transport limits were inherited implicitly from `Std.Http.Config` defaults (64 KiB of headers), and the in-process test client used different settings from production. | `defaultHttpConfig` states every limit (table below), with header bytes lowered to 32 KiB. `ServeConfig.http := defaultHttpConfig`. `TestClient.testHttpConfig` = production limits with a 1 s lingering timeout and no `Date`. | BP `HTTP edge: transport limits` (60 headers → 431; 40 KB of headers → 431; a 9000-byte header value refused) |
| RS-5 | Medium (documented) | `Std.Http.Config` | Slow clients: `headerTimeout` (5 s, whole head) and `lingeringTimeout` (20 s, **per read**) exist, but `Std.Http` has **no total-request or total-body deadline**. A client that sends one byte every < 20 s keeps its connection. | Documented in `defaultHttpConfig`. `maxConnections` (1024) bounds how many such clients a server holds. Follow-up: needs a toolchain or `Std.Http` change, or a connection-level deadline in `LeanApi/Runtime/Server.lean` once `Std.Http` exposes one. | — |
| RS-6 | Medium (documented) | `Http/Middleware.lean:209-225` | `timeout` answers 504 but **does not cancel** the inner job, which keeps a pool thread until it returns, and its effects commit. Under pool saturation, the inner app runs inline (caller-runs), so `timeout` cannot cut it short; it still answers, with no deadlock and no spurious 504. | Documented here and in the `Blocking.lean` section comment. Follow-up (owner `LeanApi/Http/Middleware.lean`): pass a cancellation token to cooperative handlers; use `Threads.trySpawn` and answer 503 rather than run inline when strict deadlines matter. | BP `edge admission with nested spawns` |
| RS-7 | Medium (**fixed in THE-287**) | `Http/Stream.lean:81` | SSE: `SseStream.toStd` does `discard <| spawnBlocking do produce …`. If the pool refuses (queue full or stopped), the error task is discarded: the producer never runs and `close` never runs, so the client gets a 200 with heartbeats only, until it disconnects. Each SSE stream also pins one pool thread for its lifetime, so concurrent producing streams are bounded by `maxThreads`, shared with requests (before, they were unbounded). | THE-287: producers run on their own bounded pool, `Http.SsePool` (a `Threads` with two threads per stream), never on the request pool. `SseStream.start` admits a stream (at most `maxStreams`, `LEANAPI_MAX_SSE_STREAMS`, default 64) before its response starts and spawns the producer with `Threads.trySpawn`; a refusal (`.busy`, or `.stopped` after `SsePool.drain`) starts nothing, and `Res.toStd` answers `503` problem+json with `Retry-After: 1` (`sseRefused`). `SseStream.toStd` keeps its type and returns an already-closed body on refusal. | `tests/LeanApiTests/SseStream.lean` (`SSE pool (RS-7)`: second stream refused as busy, its producer never runs, the transport answers 503, the legacy body is closed, the slot is reusable; after `drain`, `.stopped`) |
| RS-8 | Low (**fixed in THE-287**) | `Http/Stream.lean:35-45` | SSE `withCleanup` runs cleanup with `spawnBlocking` from an **async** task, while the producer (a pool thread) blocks on it. That caller is not a pool thread, so caller-runs does not apply. If every live thread is an SSE producer inside `withCleanup`'s `finally` at once, the cleanups can queue behind them. | THE-287: when the transport closes first, the cleanup runs on a thread the SSE pool reserves for it (each admitted stream has one, so it never queues behind the producers it must wake); when the producer finishes first, it runs on the producer's own thread. It runs exactly once (a flag), a failing cleanup does not mask the producer's outcome, and the stream's slot is released only after the producer and its cleanup are done. | `tests/LeanApiTests/SseStream.lean` (`SSE pool (RS-7)`: a blocked producer is woken on disconnect by a cleanup on another thread, once; `SSE pool (RS-8)`: a producer that finishes first runs the cleanup on its own thread, once; a failing producer still releases its slot) |
| RS-9 | Info (verified) | `Http/Stream.lean:63-96` | An abrupt client close does release the producer's thread for cooperative producers. On teardown `Std.Http` calls `Body.close` on the response stream (`Server/Connection.lean`, cleanup phase). SSE overrides `close` to cancel `closed`, after which `send` returns `false` and `isClosed` is true. A producer that ignores both, or that blocks on external data without `withCleanup`, keeps its thread. | Documented. | — |
| RS-10 | Low | `Server.lean:125-150` | Graceful shutdown released idle threads only, and logged only `draining` and `stopped`. | After `shutdownAndWait` (or `waitShutdown`), `serve` calls `blockingThreads.drain drainTimeoutMs (stopAdmitting := false)` (new `ServeConfig.drainTimeoutMs := 10000`) and logs `{"event":"leanapi.drained","complete":…,"active":…,"queued":…}`. `leanapi.ready` now logs `maxBlockingThreads` and `maxInFlightRequests`. The process-wide pool is not permanently stopped: nested work of jobs still draining (SSE cleanup) must not be refused, and a process may serve again. Apps owning a private pool use `Threads.drain`, which stops admission by default. | BP `shutdown drains…` (the drain API); `serve` itself is exercised by the native acceptance scripts, not by this suite |
| RS-11 | Info | `Server.lean:90-91` | On the no-body path an exception from the app is not logged, while the body path logs it. | Behaviour kept as it was (not a security issue); noted. | — |

### Auth (`LeanApi/Auth/*`)

| ID | Sev | Where (pre-fix) | Finding | Fix | Covered by |
|----|-----|-----------------|---------|-----|------------|
| AU-1 | Medium | `.lake/packages/leancrypto/bindings/leancrypto.c:36-41` (`leancrypto_ct_eq`) | `LeanCrypto.constantTimeEq` is `CRYPTO_memcmp` over equal lengths, but **returns early on a length mismatch** (documented upstream: "the length itself is not treated as secret"). Comparing variable-length secrets with it reveals whether a guess has the right length. | New `secureEqBytes` / `secureEq` / `constantTimeEqStr` (`Auth/Basic.lean`) compare the **SHA-256 digests** of both sides: always 32 against 32, no early exit. Used for the JWT HMAC comparison and for static tokens. Residual: the hashing time is linear in the input lengths (documented). | JS `constant-time equality` (equal; first and last byte differ; different lengths; empty vs empty; empty vs non-empty both ways; prefix and extension; Unicode; bytes; alias; and the primitive's length behaviour) |
| AU-2 | Low | `Auth/Basic.lean:116-148` | `bearer`, `basic` and `sessionCookie` delegate the comparison to an app-supplied verifier, so constant time cannot be enforced there. | Documented. New `Tokens.staticBearer` (digests precomputed, every entry compared, no early exit, empty tokens dropped) and `Tokens.matchStatic`. `Tokens.bearerAuth` already looked tokens up by digest. | JS `static bearer tokens` |
| AU-3 | Info (audited) | `leancrypto/LeanCrypto/Password.lean:57-64` | `Password.verify` derives scrypt with the stored parameters, salt and hash length, then compares equal lengths with `constantTimeEq`: constant time in the password. A malformed stored hash returns `false` at once (stored hashes are not attacker-controlled). `basicWithPasswords` makes unknown users pay a dummy verification, kept observable to the optimizer. Residual: the dummy must use the same `Params` as real hashes, or timing tells which user names exist. | Documented in `Tokens.lean`. | existing `Auth › basic unknown user` |
| AU-4 | Low (**fixed in THE-287**) | `Native/AuthStorage.lean:93,101` | Raw passwords are compared with `LeanCrypto.constantTimeEq`, which leaks length (AU-1). `Native/Auth.lean:126` compares fixed-length hex digests, which is fine. | THE-287: `Preparation.hashOf` and `Preparation.verdict` compare passwords with `LeanApi.secureEq` and the stored hash with `Auth.secureEqOption` (both present and `secureEq`-equal, or both absent), for every prepared entry; `csrfGuard` uses `secureEq` too, for uniformity. | `TestsNative/AuthStorageChecks.lean` (`leanapi_native_checks auth-storage`: absent vs empty, prefix, extension, last byte; verdicts bound to profile, password and stored hash; a refused verification; the dummy hash; CSRF) |
| JW-1 | Medium | `Auth/Jwt.lean:89-90` | The expected algorithm was hard-coded, and a non-string `alg` was coerced to `""` and reported as missing. Already safe against `none` and other algorithms, but not configurable, and the two cases were conflated. | `Policy.alg` / `VerifierConfig.alg` (default `"HS256"`); the header's `alg` must be a string **equal** to it. `none` in any case, every other value, a non-string (`.algorithm "(not a string)"`) and a missing `alg` are rejected before any signature work. A configured algorithm other than HS256 fails closed. The algorithm is never taken from the header. | JS `algorithm is the verifier's…` (`none`/`None`/`NONE`/`nOnE`, with and without signature; HS512/HS384/RS256/ES256/PS256/`hs256`/`"HS256 "`/`""`; non-string `1`/array/`null`/object/`true`; missing; RS256 header HMAC'd with the key; configured HS512 or `none`; `crit`) |
| JW-2 | Low | `Auth/Jwt.lean:61-64,87` | Shape: an empty segment decoded to empty bytes; an empty signature then failed as `.signature`, not as malformed. Strict base64url already rejected padding, `+`, `/` and whitespace. | Charset check (base64url plus `.` only), exactly three segments, non-empty segments, strict decode → `.malformed`. | JS `malformed encodings and shapes` (22 cases: 1, 2 and 4 segments, `tok.`, `tok..x`, leading dot, empty header, payload or signature, `=` padding, `+`, `/`, trailing newline or space, leading space, inner whitespace, CRLF, non-canonical trailing bits, impossible length, non-ASCII; header or payload not an object, not JSON, with trailing garbage, with a second object, not UTF-8; nesting > 32) |
| JW-3 | Medium | `Auth/Jwt.lean:66-71` | Duplicate keys and nesting depth were left entirely to `Json.parse`. Lean v4.36's parser *does* reject duplicate keys and trailing input (verified), but that is a toolchain detail: a parser that keeps one of two `sub` values is a classic verifier differential. Its recursion is unbounded in depth. | `Jwt.jsonShape` scans header and payload **before** parsing: duplicate keys in any object, compared after unescaping (so `"sub"` equals `"sub"`), and nesting deeper than `maxJsonDepth` = 32 → `.malformed`. | JS `duplicate keys` (duplicate alg, `none`/`HS256` pair, kid, sub, exp, through a `\u` escape, in a nested object; the same key at two levels is fine; direct scanner cases, including keys inside strings, an escaped quote in a key, and depth 32 accepted vs 33 refused) |
| JW-4 | Low | `Auth/Jwt.lean:110-117` | Registered claim types: `iss` was type-checked only when an issuer was configured, non-string `aud` entries were silently skipped, `sub` and `jti` were unchecked. | `exp`, `nbf`, `iat` must be numbers (as before); `sub`, `iss`, `jti` strings; `aud` a string or an array of strings. Otherwise `.malformed`. | JS `issuer, audience, subject types` |
| JW-5 | Low | `Auth/Jwt.lean:55,112-117` | Only one accepted audience could be configured. | `Policy.audiences` / `VerifierConfig.audiences`; the token's `aud` must contain any one configured value. | JS `… › audiences list` |
| JW-6 | Info | `Auth/Jwt.lean:56,97-105` | Skew semantics were already correct; they are now named and tested at the exact boundaries. | `clockSkewSec` (on `VerifierConfig` a `Nat := 30`; on `Policy` an `Option Nat` alias that overrides `leeway`, so `{ p with leeway := … }` keeps working). exp rejected when `now ≥ exp + skew`; nbf rejected when `now + skew < nbf`; iat rejected when `now + skew < iat`. | JS `time claims and clock skew boundaries` (±1 s on exp and nbf at skew 30 and 0; `leeway` 5; `clockSkewSec` wins; iat; wrong types; fractional exp) |
| JW-7 | Medium | `Auth/Jwt.lean:51-59,85` | A single key, so no rotation: changing the key invalidated every token at once. | `KeySet` (`(kid, key)` list; validated: non-empty, kids non-empty and distinct, keys ≥ 32 bytes → `.weakKey` / `.keySet`). `verifyWithKeySet ks cfg now token` selects the key by the header's string `kid`; an unknown kid is `.unknownKid kid`. Without a `kid`, `MissingKid` decides: `.requireIfMany` (default: allowed only for a single-key set), `.reject` or `.tryAll` (every key tried, no early exit). Also `signWithKid`, and `jwtBearerKeySet (keys : IO KeySet)`, which reads the set per request so keys rotate without a restart. New `JwtError` constructors `unknownKid` and `keySet`; the only exhaustive match on `JwtError` is its `ToString` instance (`Http/Endpoint.lean` matches `.error _`). | JS `key sets and rotation` (old key valid while listed; removed key and unknown kid → `unknownKid`; key A labelled kid B → `.signature`; missing kid with several keys, one key, `.reject` and `.tryAll`, and `.tryAll` with a foreign key; non-string kid; weak, empty, duplicate and empty-kid sets; alg and claim checks still apply; skew from config; HTTP authenticator before and after rotation) |
| JW-8 | Info | `Auth/Jwt.lean:94` | The HMAC comparison already used `constantTimeEq` over 32-byte values. | Now `secureEqBytes`, for uniformity (AU-1). | JS `tampering` (single bit flips in header, payload and signature; truncated signature; another key; payload swapped from another token) |
| JW-9 | Info | `Http/Endpoint.lean:288-301` | `Authenticates.jwt` calls `Jwt.verify`, so it gets all of the above, but it has no key-set variant. | Follow-up (owner `LeanApi/Http/Endpoint.lean`): `Authenticates.jwtKeySet`. | — |
| JW-10 | Info | — | There is no explicit maximum token length. | At the HTTP edge a token is bounded by `maxHeaderValueLength` (8 KiB); `Jwt.verify` called elsewhere is linear in the token's size, and JSON nesting is bounded (JW-3). | — |

## Design: nesting hazard

The cap, the reserve and caller-runs work together:

1. **Edge admission never queues** (`tryAdmit limit`). A request runs only when
   a thread is free *now* and fewer than `limit` requests are in flight;
   otherwise the answer is 503 with `Retry-After: 1`. Requests that would queue
   behind long jobs (SSE) cannot pile up, and the client gets an immediate,
   retryable answer.
2. **Reserve.** `limit` defaults to `maxThreads − maxThreads/4` (96 of 128). The
   other 32 threads are never taken by requests, so nested `timeout` jobs, SSE
   producers and cleanups, and app background jobs keep getting real threads,
   and `timeout` keeps cutting requests short, while the edge is saturated.
3. **Caller-runs.** A legacy `spawn` called from one of the pool's own threads,
   when the pool is saturated (no idle thread, `live = maxThreads`), runs the
   job inline. A pool thread therefore never waits on a queued job it spawned,
   and no cycle of threads waiting on queued children can form, at any depth
   and for any `limit` (including `limit = maxThreads`). The price: under
   saturation `timeout` cannot interrupt its inner app (RS-6), and a
   fire-and-forget spawn delays its caller.
4. The queue (`maxQueued`) serves only callers that are *not* pool threads
   (async tasks, `main`, SQLite workers). Those callers hold no pool thread, so
   their queued jobs cannot deadlock the pool; past the queue they get an error
   task.

`trySpawn` keeps plain queue semantics (no caller-runs). Waiting on a
`trySpawn` job from inside a pool job can deadlock as described, and the API
docs say to use `spawn` for nested work.

Alternatives rejected: an unbounded "overflow" thread for nested spawns
re-opens RB-1 (each level of nesting adds threads); queueing legacy callers
beyond `maxQueued` makes memory unbounded and still deadlocks pool-thread
callers.

## Defaults and rationale

| Setting | Default | Rationale |
|---------|---------|-----------|
| `Threads.new maxThreads` / `blockingThreads` | 128 (env `LEANAPI_MAX_BLOCKING_THREADS`) | Above the existing "50 blocked jobs run at once" expectation. Handlers are SQLite and FFI bound, serialised mostly by the single writer, so more threads buy little, while each thread reserves a stack. |
| `maxQueued` | 1024 (env `LEANAPI_MAX_BLOCKING_QUEUE`) | Equal to `maxConnections`. A queued job is a small closure; only non-pool callers queue. |
| Edge limit / `ServeConfig.maxInFlightRequests` | `none` → maxThreads − maxThreads/4 = 96 | Keeps a quarter (32) for nested and SSE work (see the design section). With `timeout` on every route, set it to ≤ maxThreads/2 if deadlines must hold even at saturation. |
| `ServeConfig.drainTimeoutMs` | 10 000 | Bounded wait for jobs that outlive their connection at shutdown. |
| `keepAliveMs` | 1000 (unchanged) | |
| `maxHeaders` | 50 | `Std.Http` default; 431 past it. |
| `maxHeaderBytes` | 32 KiB (was 64 KiB, implicitly) | Room for cookies and a JWT; halves worst-case header memory per connection. |
| `maxHeaderNameLength` / `maxHeaderValueLength` | 256 B / 8 KiB | A bearer JWT or a cookie must fit in 8 KiB. |
| `maxUriLength` / `maxStartLineLength` | 8 KiB / 8 KiB | |
| `headerTimeout` | 5 s | Slow-header ("Slowloris") guard. |
| `lingeringTimeout` | 20 s | Per read while a request is in progress; above the 15 s SSE heartbeat. |
| `keepAliveTimeout` / `maxRequests` / `maxConnections` | 12 s / 100 / 1024 | |
| `maxBodySize` / `maxChunkSize` | 64 MiB / 8 MiB | Transport backstop only. The effective limit is the per-route `bodyLimit` (1 MiB by default), enforced by `readLimited` before bytes are kept. Lowering the backstop could break routes configured above it. |
| JWT `clockSkewSec` (`leeway`) | 30 s | Unchanged. |
| JWT key length | ≥ 32 bytes | RFC 7518 §3.2 (unchanged; now also per key in a `KeySet`). |
| `Jwt.maxJsonDepth` | 32 | Real claim sets nest 3 or 4 levels. |
| `MissingKid` | `.requireIfMany` | A single-key set stays drop-in compatible with tokens issued without `kid`; once a second key is listed, `kid` is required. |

## Backward compatibility

* `spawnBlocking`, `Threads.new` (positional and named, `keepAliveMs` default
  kept), `Threads.spawn`, `releaseIdle`, `idleCount`, `runBlocking`,
  `Service.handler`, `ServeConfig` record syntax, `readLimited`'s signature,
  and `TestClient.sendRaw`/`request`/`get`/`postJson` are unchanged in type.
  `Threads` gains the fields `maxThreads` and `maxQueued` (its constructor was
  already private).
* `Jwt.Policy` record syntax with `key`/`issuer`/`audience`/`leeway`/
  `requireExp`/`maxAge` and `Jwt.verify`, `Jwt.sign` (byte-identical output),
  `jwtBearer`, `bearer`, `basic` and `basicWithPasswords` are unchanged. The new
  `Policy` fields have defaults.
* Behaviour changes, all rejections of tokens that were invalid or suspicious:
  empty segments are now `.malformed` (before, an empty signature gave
  `.signature`); non-string `sub`/`iss`/`jti`/`aud` entries are `.malformed`; a
  non-string `alg` is `.algorithm "(not a string)"` (before, `"(missing)"`).
* Under saturation, requests now get 503 where they used to start another
  thread.

## Not fixed / out of scope

These need edits outside the allowed paths; each has an owner file.

1. ~~**SSE refusal handling** (RS-7) and **cleanup on a pool thread** (RS-8):
   `LeanApi/Http/Stream.lean`.~~ Fixed in THE-287 (`Http.SsePool`).
2. **Cancellation of `timeout`ed work**, and an option to refuse rather than
   run inline (RS-6): `LeanApi/Http/Middleware.lean`.
3. **Total request or body deadline** (RS-5): not available in `Std.Http`
   (v4.36.0); `LeanApi/Runtime/Server.lean` once the transport exposes one.
4. ~~**Password comparison in native storage** should use `secureEq` (AU-4):
   `LeanApi/Native/AuthStorage.lean`.~~ Fixed in THE-287.
5. **Key-set JWT for typed endpoints** (JW-9): `LeanApi/Http/Endpoint.lean`.
6. A `ServeConfig` knob for the pool *size* (RB-7) would mean making
   `blockingThreads` reconfigurable, or threading a pool through middleware and
   SSE (`LeanApi/Http/*`). Environment variables are used instead.
7. Pre-existing and unrelated: `tests/LeanApiTests/Registry.lean:11` reports
   `declaration uses 'sorry'` (on `main` before this change). The
   `scripts/check_private_escapes.sh` false positive on two `TestsNative/` files
   (see "Verification") is fixed in THE-287: an `open` line is refused only when
   a namespace it opens is `Internal` or ends in `.Internal` outside the
   toolchain (`Std.…`, `Lean.…`, `Init.…`), and any `LeanApi.….Internal`
   mention is refused anywhere on a line.

## Verification

Run from the worktree root on `feat/the-284-runtime-auth`:

| Command | Result |
|---------|--------|
| `lake build LeanApi LeanApiTests leanapi_tests` | Build completed successfully |
| `lake exe leanapi_tests` | **826 passed, 0 failed**, three runs in a row (580 before this change; 246 new checks) |
| `bash scripts/axiom_audit.sh` | `axiom audit passed (333 theorems)` (exit 0) |
| `bash scripts/check_private_escapes.sh` | exit 1, **pre-existing**: it flags `open … Std.Http.Internal …` in `TestsNative/Wave3Views.lean:53` and `TestsNative/HttpWire.lean:6`, files this change does not touch. The same script over `main`'s `TestsNative/` gives the same two hits. Follow-up (owner `scripts/check_private_escapes.sh`): the regex `^\s*open\s+.*\bInternal\b` should not match `Std.Http.Internal`. |
| `lake build` (default targets, examples) | Build completed successfully |
| `lake build TestsCore TestsNative leanapi_core_tests` | Build completed successfully |
| `lake exe leanapi_native_checks` / `lake exe leanapi_core_tests` (extra; they go through the TestClient, now with production limits) | prepared runner 11/0, route and bearer checks 51/0, post app checks 37/0; `PASS leanapi_core_tests` |

**Mutation check (RB-3).** Caller-runs was disabled (`else if legacy && own`
→ `else if false` in `Threads.place`) and the suite run again: **820 passed,
6 failed**, and the process exited instead of hanging. The failures were
`no deadlock: every parent completes` (got `[none, none]`), `children ran on
their callers`, `every admitted job completes with its nested result` (got 0
of 3, even with the 1-thread reserve: two levels of nesting exhaust any fixed
reserve), `edge count back to 0`, and `no reserve: 4 admitted` /
`all complete`. This is why the design relies on caller-runs and treats the
reserve as headroom, not as the deadlock fix. The test `main` now ends with
`IO.Process.exit`, because the runtime otherwise waits for dedicated threads,
and a deadlocked job would hold the suite open.
