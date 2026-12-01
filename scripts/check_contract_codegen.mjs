// The generated browser client and its runtime (LeanContract/Fetch.mjs, LeanContract/Codecs.mjs),
// end to end and without a server:
//   1. deterministic generation: the server-free fixture (scripts/ContractCodegen.lean) is generated
//      twice, in two processes and two directories; every file must be byte-identical;
//   2. `view%` v2 query parameters: optional enum and boolean filters, order/direction enums, the
//      limit, opaque `v2.` cursors (and `v1.` bookmarks), path parameters, `Empty`-error views;
//   3. `503 storage.version_ahead` as the typed `versionAhead` failure, apart from 500 server bugs,
//      other 503s and 422 domain errors, in both envelopes and in stream terminal frames;
//   4. streamed command progress (SSE and NDJSON) decoded by the generated codec, and
//      cancellation: an abort before, during and after the request, and a server-reported one.
// Usage (from anywhere, after `lake build LeanContract`): node scripts/check_contract_codegen.mjs
import assert from 'node:assert/strict';
import { execFileSync } from 'node:child_process';
import { copyFile, mkdir, mkdtemp, readdir, readFile, rm } from 'node:fs/promises';
import { tmpdir } from 'node:os';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';

const root = resolve(dirname(fileURLToPath(import.meta.url)), '..');
const work = await mkdtemp(join(tmpdir(), 'leancontract-codegen-'));
let passed = 0;
const pass = label => { passed += 1; console.log(`  ok ${label}`); };

try {
  // 1. Generate twice (two processes, two directories) and compare bytes.
  const generate = out => execFileSync('lake', ['env', 'lean', '--run', 'scripts/ContractCodegen.lean', out],
    { cwd: root, stdio: ['ignore', 'pipe', 'inherit'] });
  const first = join(work, 'first'), second = join(work, 'second');
  generate(first); generate(second);
  const files = (await readdir(first)).sort();
  assert.deepEqual(files, ['manifest.json', 'operations.d.mts', 'operations.d.ts', 'operations.mjs']);
  assert.deepEqual((await readdir(second)).sort(), files);
  for (const name of files) {
    const [a, b] = [await readFile(join(first, name)), await readFile(join(second, name))];
    assert.ok(a.equals(b), `${name} differs between two generations`);
  }
  pass(`generation is deterministic: ${files.length} files byte-identical across two runs`);

  await mkdir(join(first, 'runtime'));
  for (const name of ['Fetch.mjs', 'Codecs.mjs'])
    await copyFile(join(root, 'LeanContract', name), join(first, 'runtime', name));
  const generated = await import(pathToFileURL(join(first, 'operations.mjs')));
  const { CallFailure, createClient, decodeHttpReply, manifest, operations, canonical } = generated;
  const { VERSION_AHEAD, ERROR_CODE_HEADER } = await import(pathToFileURL(join(first, 'runtime', 'Fetch.mjs')));
  const source = await readFile(join(first, 'operations.mjs'), 'utf8');
  const declarations = await readFile(join(first, 'operations.d.ts'), 'utf8');
  assert.equal(canonical(JSON.parse(await readFile(join(first, 'manifest.json'), 'utf8'))), canonical(manifest));
  assert.deepEqual([...source.matchAll(/^import .* from "(.*)";$/gm)].map(match => match[1]),
    ['./runtime/Fetch.mjs', './runtime/Codecs.mjs']);
  assert.equal(VERSION_AHEAD, 'storage.version_ahead');
  assert.equal(ERROR_CODE_HEADER, 'x-leanapp-error');

  // What generation decided, as the runtime sees it.
  const { catalog, entry, run, touch, legacy } = operations;
  for (const view of [catalog, entry]) {
    assert.equal(view.decodeError, undefined, 'an Empty-error view has no domain error policy');
    assert.equal(view.errorStatus, undefined);
    assert.equal(view.decodeProgress, undefined);
  }
  assert.equal(typeof run.decodeProgress, 'function');
  assert.equal(typeof run.progress?.decode, 'function');
  assert.equal(touch.decodeProgress, undefined, 'Unit progress is no stream');
  assert.equal(touch.decodeError, undefined);
  assert.deepEqual(catalog.queryParams, [
    { name: 'status', optional: true, enumValues: ['open', 'closed', 'archived'] },
    { name: 'featured', optional: true },
    { name: 'order', optional: false, enumValues: ['title', 'score'] },
    { name: 'dir', optional: false, enumValues: ['asc', 'desc'] },
    { name: 'limit', optional: false },
    { name: 'cursor', optional: true },
  ]);
  assert.match(declarations, /export type CatalogError = never;/);
  assert.match(declarations, /export type EntryError = never;/);
  assert.match(declarations, /export type RunProgress = fixture_Stage;/);
  assert.doesNotMatch(declarations, /TouchProgress/);
  assert.match(declarations, /CatalogInput = OptionalQueryInput<fixture_Catalog_Params, "status" \| "featured" \| "cursor">/);
  assert.match(declarations, /\| "cancelled" \| "versionAhead";/);
  assert.match(declarations, /errorCode\?: string \| null\): Result<Output, Error>;/);
  pass('Empty-error views, Unit progress and typed progress are generated as declared');

  // A scripted server: each request takes the next reply; a reply is a Response or a function of it.
  const requests = [];
  const encoder = new TextEncoder();
  function scripted(...replies) {
    return createClient({
      fetch: async (url, init) => {
        requests.push({ url, method: init.method, body: init.body, accept: init.headers?.accept });
        const reply = replies.shift();
        assert.ok(reply, `unexpected request ${init.method} ${url}`);
        return typeof reply === 'function' ? reply(url, init) : reply;
      },
    });
  }
  const json = (body, status = 200, headers = {}) =>
    new Response(typeof body === 'string' ? body : JSON.stringify(body),
      { status, headers: { 'content-type': 'application/json', ...headers } });
  const failsWith = (promise, kind, code) => assert.rejects(promise, error =>
    error instanceof CallFailure && error.kind === kind && error.code === code);
  const none = { tag: 'none' }, some = value => ({ tag: 'some', value }), ctor = tag => ({ tag, value: null });

  // 2. `view%` v2 query parameters and cursors.
  const page = { order: ctor('title'), dir: ctor('asc'), limit: 20n };
  const textToken = 'v2.42.t.104-101-108-108-111-32-119-111-114-108-100'; // "hello world" after row 42
  const tokens = [textToken, 'v2.7.i.-12', 'v2.9.n', 'v2.3.t.233-28450', 'v1.42.t.68656c6c6f'];
  const empty = { ok: { rows: [], nextCursor: none, totalCount: none } };
  const views = scripted(...Array.from({ length: 5 + tokens.length }, () => json(empty)), json({ ok: none }));
  await views.call(catalog.identity, page);
  await views.call(catalog.identity, { ...page, status: none, featured: null, cursor: undefined });
  await views.call(catalog.identity, { ...page, status: some(ctor('archived')), featured: some(false) });
  await views.call(catalog.identity, { ...page, order: ctor('score'), dir: ctor('desc'), status: some(ctor('open')) });
  for (const token of tokens) await views.call(catalog.identity, { ...page, cursor: some(token) });
  await views.call(catalog.identity, { ...page, limit: 9007199254740993n });
  await views.call(entry.identity, { slug: 'multi word/slug é' });
  assert.deepEqual(requests.splice(0).map(({ url, method, body }) => [method, url, body]), [
    ['GET', '/views/catalog?dir=asc&limit=20&order=title', undefined],
    ['GET', '/views/catalog?dir=asc&limit=20&order=title', undefined],
    ['GET', '/views/catalog?dir=asc&featured=false&limit=20&order=title&status=archived', undefined],
    ['GET', '/views/catalog?dir=desc&limit=20&order=score&status=open', undefined],
    ...tokens.map(token => ['GET', `/views/catalog?cursor=${token}&dir=asc&limit=20&order=title`, undefined]),
    ['GET', '/views/catalog?dir=asc&limit=9007199254740993&order=title', undefined],
    ['GET', '/views/entry/multi%20word%2Fslug%20%C3%A9', undefined],
  ]);
  pass('optional enum/boolean filters, order and direction enums, the limit and path parameters serialize canonically');
  pass(`cursor tokens stay opaque and byte-exact in the URL (${tokens.length} v2./v1. shapes)`);

  // A cursor read from a page goes back unchanged; the page decodes to typed rows.
  const pager = scripted(
    json({ ok: { rows: [{ id: 1, title: 'A', status: 'open', score: -3 }], nextCursor: some(textToken), totalCount: some(41) } }),
    json(empty));
  const firstPage = await pager.call(catalog.identity, page);
  assert.deepEqual(firstPage, { ok: true, value: {
    rows: [{ id: 1n, title: 'A', status: ctor('open'), score: -3n }], nextCursor: some(textToken), totalCount: some(41n) } });
  await pager.call(catalog.identity, { ...page, cursor: firstPage.value.nextCursor });
  assert.equal(requests.splice(0)[1].url, `/views/catalog?cursor=${textToken}&dir=asc&limit=20&order=title`);
  assert.deepEqual(await scripted(json({ ok: none })).call(entry.identity, { slug: 'missing' }), { ok: true, value: none });
  requests.splice(0);
  pass('a PageResult cursor round-trips into the next request; a missing byKey row is none');

  // Input refused before any request: a misspelled enum, a missing required parameter, a bad cursor value.
  const refusing = scripted();
  await failsWith(refusing.call(catalog.identity, { ...page, status: some(ctor('bogus')) }), 'decode', 'encode.variant');
  await failsWith(refusing.call(catalog.identity, { ...page, order: ctor('bogus') }), 'decode', 'encode.variant');
  await assert.rejects(refusing.call(catalog.identity, { dir: ctor('asc'), limit: 20n }), { kind: 'decode' });
  await failsWith(refusing.call(catalog.identity, { ...page, cursor: some(42) }), 'decode', 'encode.string');
  await failsWith(refusing.call(entry.identity, { slug: '..' }), 'decode', 'encode.path_segment');
  assert.deepEqual(requests, []);
  pass('bad enum, missing parameter and bad cursor input are refused client-side, before the network');

  // An Empty-error view has no domain errors: a bad cursor is the framework's 400, and an error
  // body that looks like a domain error is a protocol failure.
  await failsWith(scripted(json({ error: 'badRequest' }, 400, { [ERROR_CODE_HEADER]: 'request.decode' }))
    .call(catalog.identity, page), 'protocol', 'request.bad_request');
  await failsWith(scripted(json({ error: 'invalid' }, 422)).call(catalog.identity, page), 'protocol', 'response.unknown_error');
  await failsWith(scripted(json({ error: 'notFound' }, 404)).call(entry.identity, { slug: 'x' }), 'protocol', 'operation.not_found');
  requests.splice(0);
  pass('Empty-error views: framework failures stay framework failures; no domain error can be decoded');

  // 3. `503 storage.version_ahead`, against other 503s, 500s and 422 domain errors.
  const versionAhead = { [ERROR_CODE_HEADER]: VERSION_AHEAD };
  const replies = [
    // [label, response, expected]
    ['503 unavailable + storage.version_ahead', json({ error: 'unavailable' }, 503, versionAhead), ['versionAhead', VERSION_AHEAD]],
    ['503 unavailable, no header (unchanged)', json({ error: 'unavailable' }, 503), ['transport', 'server.unavailable']],
    ['503 unavailable + database.busy (unchanged)', json({ error: 'unavailable' }, 503, { [ERROR_CODE_HEADER]: 'database.busy' }), ['transport', 'server.unavailable']],
    ['500 internal + storage.corrupt', json({ error: 'internal' }, 500, { [ERROR_CODE_HEADER]: 'storage.corrupt' }), ['protocol', 'server.internal']],
    ['500 internal + a stray version_ahead header', json({ error: 'internal' }, 500, versionAhead), ['protocol', 'server.internal']],
    ['503 with a domain error body', json({ error: 'invalid' }, 503, versionAhead), ['protocol', 'response.invalid_domain_error']],
  ];
  for (const [label, response, [kind, code]] of replies) {
    await failsWith(scripted(response).call(run.identity, { source: 'x' }), kind, code);
    pass(`plain envelope: ${label} → ${kind} ${code}`);
  }
  assert.deepEqual(await scripted(json({ error: 'invalid' }, 422)).call(run.identity, { source: 'x' }),
    { ok: false, error: ctor('invalid') });
  assert.deepEqual(await scripted(json({ error: { tag: 'rejected', reason: 'too large' } }, 422, versionAhead))
    .call(run.identity, { source: 'x' }), { ok: false, error: { tag: 'rejected', value: { reason: 'too large' } } });
  assert.deepEqual(await scripted(json({ error: 'busy' }, 409)).call(run.identity, { source: 'x' }),
    { ok: false, error: ctor('busy') });
  pass('plain envelope: 422/409 domain errors stay typed values, even next to a version_ahead header');

  // The milestone-1 RPC envelope carries the code in the body.
  const identity = legacy.identity;
  const legacyReplies = [
    [json({ tag: 'protocol', code: VERSION_AHEAD }, 503), ['versionAhead', VERSION_AHEAD]],
    [json({ tag: 'protocol', code: VERSION_AHEAD }, 500), ['protocol', VERSION_AHEAD]],
    [json({ tag: 'protocol', code: 'storage.corrupt' }, 500), ['protocol', 'storage.corrupt']],
    [json({ tag: 'protocol', code: 'infrastructure.unavailable' }, 503), ['protocol', 'infrastructure.unavailable']],
  ];
  for (const [response, [kind, code]] of legacyReplies) await failsWith(scripted(response).call(identity, { note: 'n' }), kind, code);
  assert.deepEqual(await scripted(json({ operation: identity, tag: 'domainError', value: { tag: 'invalid', value: null } }, 422))
    .call(identity, { note: 'n' }), { ok: false, error: ctor('invalid') });
  assert.equal(JSON.parse(requests.at(-1).body).operation.name, 'legacy');
  pass('RPC envelope: 503 storage.version_ahead is versionAhead; the same code at 500 and other 503 codes are not');

  // `decodeHttpReply` takes the header value as its optional fourth argument (old callers pass three).
  assert.throws(() => decodeHttpReply(run, 503, { error: 'unavailable' }, VERSION_AHEAD), { kind: 'versionAhead' });
  assert.throws(() => decodeHttpReply(run, 503, { error: 'unavailable' }), { kind: 'transport', code: 'server.unavailable' });
  pass('decodeHttpReply(operation, status, body, errorCode?) is backward compatible');

  // 4. Streamed progress, decoded by the generated `Stage` codec.
  const sse = 'text/event-stream; charset=UTF-8', ndjson = 'application/x-ndjson';
  // `open` leaves the stream unfinished, so only the client can end it (by cancelling it).
  const streamed = (type, text, { bytewise = false, open = false, onCancel = () => {} } = {}) => () => new Response(new ReadableStream({
    start(controller) {
      const bytes = encoder.encode(text);
      if (bytewise) for (const byte of bytes) controller.enqueue(Uint8Array.of(byte));
      else controller.enqueue(bytes);
      if (!open) controller.close();
    },
    cancel: onCancel,
  }), { headers: { 'content-type': type } });
  const receipt = { ok: { job: 7, elapsed: 1500 } };
  const result = { ok: true, value: { job: 7n, elapsed: 1500n } };
  const sseText = ': keepalive\r\n\r\nevent: progress\r\ndata: "queued"\r\n\r\nevent: progress\ndata: "running"\n\n' +
    `event: note\ndata: {}\n\nevent: result\ndata: ${JSON.stringify({ status: 200, body: receipt })}\n\n`;
  const ndjsonText = '{"event":"progress","data":"queued"}\n\n{"event":"note","data":{}}\r\n' +
    `{"event":"progress","data":"running"}\r\n${JSON.stringify({ event: 'result', data: { status: 200, body: receipt } })}`;
  for (const [label, type, text] of [['SSE', sse, sseText], ['NDJSON', ndjson, ndjsonText]]) {
    for (const bytewise of [false, true]) {
      const stages = [];
      assert.deepEqual(await scripted(streamed(type, text, { bytewise })).call(run.identity, { source: 'x' },
        { onProgress: stage => stages.push(stage) }), result);
      assert.deepEqual(stages, [ctor('queued'), ctor('running')]);
    }
    const request = requests.splice(0).at(-1);
    assert.equal(request.accept, 'text/event-stream, application/json');
    assert.equal(request.body, '{"source":"x"}');
    pass(`${label}: typed progress frames reach onProgress in order, then the typed result (whole and byte-split)`);
  }

  // Terminal error frames use the same classification as buffered replies.
  const terminal = (data, type = sse) => streamed(type, type === sse
    ? `event: error\ndata: ${JSON.stringify(data)}\n\n` : `${JSON.stringify({ event: 'error', data })}\n`);
  const progressCall = (reply, onProgress = () => {}) => scripted(reply).call(run.identity, { source: 'x' }, { onProgress });
  assert.deepEqual(await progressCall(terminal({ status: 422, body: { error: 'invalid' } })), { ok: false, error: ctor('invalid') });
  await failsWith(progressCall(terminal({ status: 503, body: { error: 'unavailable' }, code: VERSION_AHEAD })), 'versionAhead', VERSION_AHEAD);
  await failsWith(progressCall(terminal({ status: 503, body: { error: 'unavailable' }, code: VERSION_AHEAD }, ndjson)), 'versionAhead', VERSION_AHEAD);
  await failsWith(progressCall(terminal({ status: 503, body: { error: 'unavailable' } })), 'transport', 'server.unavailable');
  await failsWith(progressCall(terminal({ status: 500, body: { error: 'internal' }, code: VERSION_AHEAD })), 'protocol', 'server.internal');
  await failsWith(progressCall(terminal({ status: 503, body: { error: 'unavailable' }, code: 7 })), 'protocol', 'response.invalid_event_status');
  pass('stream terminal frames: domain errors, 503 version_ahead (with the frame code) and 500s classified like buffered replies');

  // Bad frames are typed failures, and the stream is released.
  let released = 0;
  await failsWith(progressCall(streamed(sse, 'event: progress\ndata: "bogus"\n\n',
    { open: true, onCancel: () => { released += 1; } })), 'decode', 'decode.unknown_tag');
  await failsWith(progressCall(streamed(ndjson, '{"event":"progress","data":"bogus"}\n',
    { open: true, onCancel: () => { released += 1; } })), 'decode', 'decode.unknown_tag');
  await failsWith(progressCall(streamed(ndjson, '{"event":"progress"}\n')), 'decode', 'decode.object');
  await failsWith(progressCall(streamed(ndjson, 'not json\n')), 'decode', 'response.invalid_event_json');
  await failsWith(progressCall(streamed(ndjson, '{"event":"progress","data":"queued"}\n')), 'protocol', 'response.missing_terminal_event');
  await failsWith(progressCall(streamed(sse, `event: result\ndata: ${JSON.stringify({ status: 200, body: receipt })}`)),
    'protocol', 'response.missing_terminal_event');
  assert.equal(released, 2, 'a failed stream is cancelled, not left open');
  pass('malformed progress, malformed NDJSON and a missing terminal frame are typed failures');

  // Streams only where asked, and progress only where declared.
  await failsWith(scripted(streamed(ndjson, '')).call(run.identity, { source: 'x' }), 'protocol', 'response.unexpected_stream');
  await failsWith(scripted().call(touch.identity, { id: 1n }, { onProgress() {} }), 'protocol', 'operation.progress_unavailable');
  await failsWith(scripted().call(catalog.identity, page, { onProgress() {} }), 'protocol', 'operation.progress_unavailable');
  assert.deepEqual(await scripted(json({ ok: null })).call(touch.identity, { id: 1n }), { ok: true, value: null });
  assert.equal(requests.splice(0).at(-1).accept, undefined);
  pass('a stream nobody asked for is refused; onProgress on a Unit-progress command or a view is refused');

  // Cancellation: before the request, while waiting, mid-stream, and reported by the server.
  const before = new AbortController();
  before.abort();
  await failsWith(scripted().call(run.identity, { source: 'x' }, { signal: before.signal, onProgress() {} }), 'cancelled', 'request.cancelled');
  assert.deepEqual(requests, []);

  const waiting = new AbortController();
  const pending = scripted((_url, init) => new Promise((_resolve, reject) => init.signal.addEventListener('abort',
    () => reject(new DOMException('aborted', 'AbortError')), { once: true })))
    .call(run.identity, { source: 'x' }, { signal: waiting.signal, onProgress() {} });
  await new Promise(resolve => setTimeout(resolve, 0));
  waiting.abort();
  await failsWith(pending, 'cancelled', 'request.cancelled');

  for (const [label, type, text] of [['SSE', sse, sseText], ['NDJSON', ndjson, ndjsonText]]) {
    const midway = new AbortController();
    const stages = [];
    let disconnected = false;
    const live = () => new Response(new ReadableStream({
      start(controller) { controller.enqueue(encoder.encode(text)); }, // never closes: only an abort ends it
      cancel() { disconnected = true; },
    }), { headers: { 'content-type': type } });
    await failsWith(scripted(live).call(run.identity, { source: 'x' }, {
      signal: midway.signal, onProgress: stage => { stages.push(stage); midway.abort(); },
    }), 'cancelled', 'request.cancelled');
    assert.deepEqual(stages, [ctor('queued')], `${label}: no progress after the abort, not even from the same chunk`);
    assert.equal(disconnected, true, `${label}: the stream is cancelled`);
  }

  await failsWith(scripted(json({ error: 'conflict' }, 409, { [ERROR_CODE_HEADER]: 'request.cancelled' }))
    .call(run.identity, { source: 'x' }), 'cancelled', 'request.cancelled');
  await failsWith(scripted(json({ tag: 'protocol', code: 'request.cancelled' }, 409)).call(identity, { note: 'n' }),
    'cancelled', 'request.cancelled');
  await failsWith(progressCall(terminal({ status: 409, body: { error: 'conflict' }, code: 'request.cancelled' })),
    'cancelled', 'request.cancelled');
  await failsWith(scripted(json({ error: 'conflict' }, 409)).call(run.identity, { source: 'x' }), 'protocol', 'request.conflict');
  requests.splice(0);
  pass('cancellation is one failure (cancelled, request.cancelled): aborted before, while waiting, mid-stream (SSE and NDJSON), or reported by the server');

  console.log(`PASS check_contract_codegen: ${passed} checks`);
} finally {
  await rm(work, { recursive: true, force: true });
}
