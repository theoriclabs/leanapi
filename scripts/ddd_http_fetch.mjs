import assert from 'node:assert/strict';
import { createHttpClient } from '../LeanContract/Fetch.mjs';

const identity = { namespace: 'checks', name: 'progress', version: '1' };
const operation = {
  identity, kind: 'command', method: 'POST', path: '/progress', body: 'plain',
  encodeInput: value => value,
  decodeProgress: value => value.stage,
  decodeOutput: value => value,
  decodeError: value => value.tag,
  errorStatus: () => 409,
};
const encoder = new TextEncoder();
const headers = { 'content-type': 'text/event-stream; charset=UTF-8' };
const makeClient = fetch => createHttpClient({ operations: [operation], fetch });

let stopped = false;
const streamed = makeClient((url, init) => {
  assert.equal(url, '/progress');
  assert.equal(init.headers.accept, 'text/event-stream, application/json');
  assert.equal(init.body, '{"label":"run"}');
  const frames = ': keepalive\r\n\r\nevent: progress\r\ndata: {"stage":\r\ndata: "éxecuting"}\r\n\r\n' +
    'event: result\ndata: {"status":200,"body":{"ok":42}}\n\n';
  return new Response(new ReadableStream({
    start(controller) {
      for (const byte of encoder.encode(frames)) controller.enqueue(Uint8Array.of(byte));
    },
    cancel() { stopped = true; },
  }), { headers });
});
const stages = [];
assert.deepEqual(await streamed.call(identity, { label: 'run' }, {
  onProgress: stage => stages.push(stage),
}), { ok: true, value: 42 });
assert.deepEqual(stages, ['éxecuting']);
assert.equal(stopped, true);

const buffered = makeClient((_url, init) => {
  assert.equal(init.headers.accept, undefined);
  return new Response('{"ok":42}', { headers: { 'content-type': 'application/json' } });
});
assert.deepEqual(await buffered.call(identity, { label: 'run' }), { ok: true, value: 42 });

const domain = makeClient(() => new Response(
  'event: error\ndata: {"status":409,"body":{"error":"denied"}}\n\n', { headers }));
assert.deepEqual(await domain.call(identity, {}, { onProgress() {} }), { ok: false, error: 'denied' });

const truncated = makeClient(() => new Response('event: result\ndata: {"status":200}', { headers }));
await assert.rejects(truncated.call(identity, {}, { onProgress() {} }), { code: 'response.missing_terminal_event' });

const controller = new AbortController();
let disconnected = false;
const aborted = makeClient(() => new Response(new ReadableStream({
  start(stream) {
    stream.enqueue(encoder.encode('event: progress\ndata: {"stage":"queued"}\n\n'));
  },
  cancel() { disconnected = true; },
}), { headers }));
await assert.rejects(aborted.call(identity, {}, {
  signal: controller.signal,
  onProgress() { controller.abort(); },
}), { kind: 'cancelled', code: 'request.cancelled' });
assert.equal(disconnected, true);
console.log('PASS: fetch SSE negotiation, framed progress, terminal results and abort');
