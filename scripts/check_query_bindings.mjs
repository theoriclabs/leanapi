// Generate the fixture with:
//   lake env lean --run TestsNative/QueryBinding.lean .lake/typed-query-fixture
// Then run this script with that directory as its only argument.
import assert from 'node:assert/strict';
import { copyFile, mkdir, readFile } from 'node:fs/promises';
import { resolve, join } from 'node:path';
import { pathToFileURL } from 'node:url';
import { createHttpClient, defineHttpOperation } from '../LeanContract/Fetch.mjs';

const out = resolve(process.argv[2] ?? '.lake/typed-query-fixture');
await mkdir(join(out, 'runtime'), { recursive: true });
for (const name of ['Fetch.mjs', 'Codecs.mjs'])
  await copyFile(new URL(`../LeanContract/${name}`, import.meta.url), join(out, 'runtime', name));

const { CallFailure, createClient, manifest, operations } = await import(pathToFileURL(join(out, 'operations.mjs')));
const { search, byPath, save } = operations;
assert.deepEqual(search.queryParams, [
  { name: 'text', optional: false },
  { name: 'enabled', optional: false },
  { name: 'delta', optional: false },
  { name: 'limit', optional: true },
  { name: 'sort', optional: true, enumValues: ['live', 'archived'] },
]);
assert.deepEqual(manifest.operations.find(op => op.name === 'search').http.queryParams, search.queryParams);
assert.equal(manifest.operations.find(op => op.name === 'byPath').http.queryParams, undefined);
assert.match(await readFile(join(out, 'operations.d.mts'), 'utf8'), /SearchInput = OptionalQueryInput<.*"limit" \| "sort">/);

const requests = [];
const client = createClient({
  fetch: async (url, init) => {
    requests.push({ url, method: init.method, body: init.body });
    return new Response(url.startsWith('/search/') ?
      '{"ok":{"mode":"live","delta":-7,"enabled":false,"text":"café +&/?=%","limit":{"tag":"none"},"sort":{"tag":"none"}}}' :
      '{"ok":"saved"}');
  },
});
const input = { text: 'café +&/?=%', mode: { tag: 'live', value: null }, enabled: false, delta: -7n };
const canonical = '/search/live?delta=-7&enabled=false&text=caf%C3%A9+%2B%26%2F%3F%3D%25';
assert.equal((await client.call(search.identity, input)).value.delta, -7n);
await client.call(search.identity, { delta: -7n, enabled: false, mode: input.mode, text: input.text, sort: null, limit: undefined });
await client.call(search.identity, { ...input, limit: { tag: 'some', value: 9007199254740993n },
  sort: { tag: 'some', value: { tag: 'archived', value: null } } });
assert.deepEqual(requests.splice(0), [
  { url: canonical, method: 'GET', body: undefined },
  { url: canonical, method: 'GET', body: undefined },
  { url: '/search/live?delta=-7&enabled=false&limit=9007199254740993&sort=archived&text=caf%C3%A9+%2B%26%2F%3F%3D%25',
    method: 'GET', body: undefined },
]);

const rejects = (promise, code) => assert.rejects(promise, error => error instanceof CallFailure && error.code === code);
await rejects(client.call(search.identity, { ...input, text: undefined }), 'encode.string');
await rejects(client.call(search.identity, { ...input, delta: '01' }), 'encode.int');
await rejects(client.call(search.identity, { ...input, mode: { tag: 'bogus', value: null } }), 'encode.variant');
await rejects(client.call(search.identity, { ...input, sort: { tag: 'some', value: { tag: 'bogus', value: null } } }),
  'encode.variant');
await rejects(client.call(byPath.identity, { id: 7n, active: true, label: '..' }), 'encode.path_segment');
assert.deepEqual(requests, []);

await client.call(byPath.identity, { id: 7n, active: true, label: 'café/a+b, !' });
await client.call(save.identity, { mode: input.mode, text: input.text });
assert.deepEqual(requests.splice(0), [
  { url: '/by-path/7/true/caf%C3%A9%2Fa%2Bb%2C%20%21', method: 'GET', body: undefined },
  { url: '/save/live', method: 'POST', body: '{"text":"café +&/?=%"}' },
]);

const raw = { identity: search.identity, kind: 'query', path: '/plain', body: 'plain',
  encodeInput: value => value, decodeOutput: value => value };
const rawRequests = [];
const rawClient = spec => createHttpClient({ operations: [{ ...raw, ...spec }], fetch: async (url, init) => {
  rawRequests.push({ url, method: init.method, body: init.body });
  return new Response(init.method === 'HEAD' ? null : '{"ok":null}');
} });
for (const method of ['POST', 'PUT', 'PATCH', 'HEAD', 'DELETE']) {
  const sendBody = ['POST', 'PUT', 'PATCH'].includes(method);
  await rawClient({ method, queryParams: [{ name: 'mode', optional: true, enumValues: ['live'] }] })
    .call(raw.identity, { mode: 'live', payload: 'ok' });
  assert.deepEqual(rawRequests.pop(), { url: '/plain?mode=live', method, body: sendBody ? '{"payload":"ok"}' : undefined });
}
const typed = rawClient({ method: 'GET', queryParams: [{ name: 'mode', optional: false, enumValues: ['live'] }] });
await assert.rejects(typed.call(raw.identity, {}), { code: 'encode.missing_query_parameter' });
await assert.rejects(typed.call(raw.identity, { mode: ['live', 'live'] }), { code: 'encode.query_parameter' });
await assert.rejects(typed.call(raw.identity, { mode: 'bogus' }), { code: 'encode.query_enum' });
assert.throws(() => defineHttpOperation({ ...raw, method: 'GET', queryParams: [
  { name: 'mode', optional: true }, { name: 'mode', optional: false },
] }), /http.invalid_query_params/);
assert.throws(() => defineHttpOperation({ ...raw, method: 'GET', path: '/:mode', params: ['mode'],
  queryParams: [{ name: 'mode', optional: false }] }), /http.invalid_query_params/);
assert.deepEqual(rawRequests, []);
console.log('PASS typed query bindings and canonical URLs');
