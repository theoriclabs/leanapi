// External work through the generated client (THE-288, LAPI-5), against a served app:
//   node scripts/check_external_fetch.mjs <baseURL> <clientDir>
// `leanapi_native_checks external` runs it: it emits the gateway app's client
// (`LEANAPP_EMIT_CLIENT`, `TestsNative/ExternalCapTests.lean`), serves the app over TCP on SQLite
// or PostgreSQL, and points this script at both. With `LeanContract/Fetch.mjs`, it checks:
//   1. the served manifest is the embedded one (it carries the command's progress schema);
//   2. `.ok` with typed progress frames, over SSE (what Fetch.mjs asks for) and NDJSON (a fetch that
//      prefers `application/x-ndjson`), then the typed receipt, and the same call buffered;
//   3. a payload domain error (`compileFailed {detail, line}`), buffered and as a terminal frame;
//   4. `timedOut` after the capability's timeout, and a client abort mid-stream as `cancelled`;
//   5. a framework failure in a terminal frame (an engine that throws) as a protocol failure.
import assert from 'node:assert/strict';
import { copyFile, mkdir } from 'node:fs/promises';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';

const [baseURL, clientDir] = process.argv.slice(2);
if (!baseURL || !clientDir) throw new Error('usage: check_external_fetch.mjs <baseURL> <clientDir>');
const root = resolve(dirname(fileURLToPath(import.meta.url)), '..');
await mkdir(join(clientDir, 'runtime'), { recursive: true });
for (const name of ['Fetch.mjs', 'Codecs.mjs'])
  await copyFile(join(root, 'LeanContract', name), join(clientDir, 'runtime', name));
const { createClient, operations, CallFailure } = await import(pathToFileURL(join(clientDir, 'operations.mjs')));

let passed = 0;
const pass = label => { passed += 1; console.log(`  ok ${label}`); };
const gateway = user => ({
  'x-gateway-secret': 'lapi5-gateway-secret', 'x-gateway-user': user,
  'x-gateway-allowed': 'true', 'x-gateway-email-verified': 'true',
});
// The gateway adds identity headers; `ndjson` makes the request prefer NDJSON. Media types seen are recorded.
const media = [];
function client(user, { ndjson = false } = {}) {
  return createClient({
    baseURL, verify: true,
    fetch: async (url, init = {}) => {
      const headers = { ...(init.headers ?? {}), ...gateway(user) };
      if (ndjson && headers.accept) headers.accept = 'application/x-ndjson';
      const response = await fetch(url, { ...init, headers });
      media.push(response.headers.get('content-type'));
      return response;
    },
  });
}
const draft = (source, hardware = 'H200') =>
  ({ draft: { hardware: { tag: hardware, value: null }, dsl: { tag: 'cuda', value: null }, source } });
const stages = ['queued', 'compiling', 'executing', 'profiling'];
const { SimulateKernel, AcceptTos } = operations;

const ada = client('fetch-ada');
// 1. A command that streams: the manifest check runs before the first call.
assert.deepEqual(await ada.call(AcceptTos.identity, { version: '2026-11-29' }), { ok: true, value: null });
pass('the served manifest matches the embedded one; AcceptTos as a gateway user');

// 2. `.ok`, streamed over SSE, NDJSON, and buffered.
for (const [label, c, type] of [['SSE', ada, 'text/event-stream'], ['NDJSON', client('fetch-ada', { ndjson: true }), 'application/x-ndjson']]) {
  const seen = [];
  const result = await c.call(SimulateKernel.identity, draft('ok'), { onProgress: stage => seen.push(stage.tag) });
  assert.deepEqual(seen, stages, `${label}: progress frames`);
  assert.equal(media.at(-1), type, `${label}: framing`);
  assert.equal(result.ok, true);
  assert.equal(result.value.output.simulatorSha, 'sha-ok');
  assert.equal(result.value.output.cycles, 2n);
  pass(`${label}: typed progress (${seen.join(', ')}), then the typed receipt (run ${result.value.run})`);
}
const buffered = await ada.call(SimulateKernel.identity, draft('ok'));
assert.equal(buffered.ok, true);
assert.equal(media.at(-1).split(';')[0], 'application/json');
pass('buffered: one JSON reply, no frames');

// 3. A payload domain error, buffered and as the terminal frame.
const expected = { tag: 'compileFailed', value: { detail: 'unexpected token', line: { tag: 'some', value: 3n } } };
assert.deepEqual(await ada.call(SimulateKernel.identity, draft('compile-error')), { ok: false, error: expected });
const seen = [];
assert.deepEqual(await ada.call(SimulateKernel.identity, draft('compile-error'), { onProgress: stage => seen.push(stage.tag) }),
  { ok: false, error: expected });
assert.deepEqual(seen, ['compiling']);
pass('compileFailed {detail, line}: the payload error, buffered and after its progress frame');
assert.deepEqual(await ada.call(SimulateKernel.identity, draft('ok', 'GB300')),
  { ok: false, error: { tag: 'uncalibrated', value: { hardware: { tag: 'GB300', value: null } } } });
pass('uncalibrated {hardware}: a rule failure before the call');

// 4. The capability's timeout, and a client abort mid-stream.
const started = Date.now();
assert.deepEqual(await ada.call(SimulateKernel.identity, draft('slow'), { onProgress() {} }),
  { ok: false, error: { tag: 'timedOut', value: null } });
assert.ok(Date.now() - started >= 1400, 'the timeout is the capability\'s 1500 ms');
pass(`timedOut after ${Date.now() - started} ms`);
const abort = new AbortController();
await assert.rejects(ada.call(SimulateKernel.identity, draft('slow'),
  { signal: abort.signal, onProgress: () => abort.abort() }),
  error => error instanceof CallFailure && error.kind === 'cancelled' && error.code === 'request.cancelled');
pass('an abort after the first frame is the cancelled failure');

// 5. A framework failure in a terminal frame: the engine threw.
await assert.rejects(ada.call(SimulateKernel.identity, draft('crash'), { onProgress() {} }),
  error => error instanceof CallFailure && error.kind === 'protocol' && error.code === 'server.internal');
pass('an engine crash ends the stream with a framework error frame');

console.log(`PASS external work through the generated client: ${passed} checks`);
