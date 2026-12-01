// Browser transport for explicitly registered operation codecs, independent of LeanJS ABI.
// Domain results are values; every other failure is a `CallFailure` whose `kind` mirrors the portable
// `Contract.CallFailure` (LeanContract/CallFailure.lean): transport, protocol, decode, incompatible,
// unauthenticated, forbidden, cancelled, and versionAhead (`503 storage.version_ahead`).
export class CallFailure extends Error {
  constructor(kind, code, detail = null) {
    super(code); this.name = 'CallFailure'; this.kind = kind; this.code = code; this.detail = detail;
  }
}

export function wireObject(value, keys) {
  if (!value || typeof value !== 'object' || Array.isArray(value) ||
      Object.keys(value).length !== keys.length || keys.some(key => !Object.hasOwn(value, key)))
    throw new CallFailure('decode', 'decode.object', value);
  return value;
}

function checkedIdentity(value) {
  wireObject(value, ['namespace', 'name', 'version']);
  if (['namespace', 'name', 'version'].some(key => typeof value[key] !== 'string' || value[key].length === 0))
    throw new CallFailure('decode', 'operation.invalid_identity', value);
  return value;
}

export function equalIdentity(left, right) {
  checkedIdentity(left); checkedIdentity(right);
  return left.namespace === right.namespace && left.name === right.name && left.version === right.version;
}

export function encodeNat(value) {
  if (typeof value !== 'bigint' || value < 0n) throw new CallFailure('decode', 'encode.nat', value);
  return { tag: 'nat', value: value.toString() };
}

export function decodeNat(value) {
  wireObject(value, ['tag', 'value']);
  if (value.tag !== 'nat' || typeof value.value !== 'string' || !/^(0|[1-9][0-9]*)$/.test(value.value))
    throw new CallFailure('decode', 'decode.nat', value);
  return BigInt(value.value);
}

const identityKey = value => JSON.stringify([value.namespace, value.name, value.version]);

// `Contract.versionAheadCode`: a stored `Versioned` row is newer than the server's code (after a
// rollback). Served as 503; retry later. Never a 500 server bug, never a domain error.
export const VERSION_AHEAD = 'storage.version_ahead';
// `Contract.cancelledCode`: a client abort, or a server that saw the client go.
export const CANCELLED = 'request.cancelled';
// `Contract.Envelope.errorCodeHeader`: the precise code behind a decision-5 framework class.
export const ERROR_CODE_HEADER = 'x-leanapp-error';
const cancelled = (detail = null) => new CallFailure('cancelled', CANCELLED, detail);

const bodylessMethods = ['GET', 'HEAD', 'DELETE'];
const bodyMethods = ['POST', 'PUT', 'PATCH'];

function checkRoute(spec) {
  const method = spec.method ?? 'POST', body = spec.body ?? 'envelope';
  const params = spec.params ?? [], declaredQuery = spec.queryParams ?? [];
  if (![...bodylessMethods, ...bodyMethods].includes(method)) throw new TypeError('http.invalid_method');
  if (!['envelope', 'plain'].includes(body)) throw new TypeError('http.invalid_body');
  if (!Array.isArray(params) || params.some(name => typeof name !== 'string' || name === '') ||
      new Set(params).size !== params.length) throw new TypeError('http.invalid_params');
  const segments = spec.path.split('/').slice(1).filter(part => part.startsWith(':')).map(part => part.slice(1));
  if (segments.length !== params.length || segments.some((name, index) => name !== params[index])) throw new TypeError('http.params_mismatch');
  if ((method !== 'POST' || params.length > 0) && body === 'envelope') throw new TypeError('http.envelope_requires_literal_post');

  if (!Array.isArray(declaredQuery)) throw new TypeError('http.invalid_query_params');
  const names = new Set(params);
  const queryParams = declaredQuery.map(param => {
    if (!param || typeof param.name !== 'string' || param.name.length === 0 ||
        !param.name.isWellFormed() || typeof param.optional !== 'boolean' || names.has(param.name))
      throw new TypeError('http.invalid_query_params');
    const { name, optional, enumValues } = param;
    names.add(name);
    if (enumValues === undefined) return Object.freeze({ name, optional });
    if (!Array.isArray(enumValues) || enumValues.some(value => typeof value !== 'string' || !value.isWellFormed()) ||
        new Set(enumValues).size !== enumValues.length) throw new TypeError('http.invalid_query_enum');
    return Object.freeze({ name, optional, enumValues: Object.freeze([...enumValues]) });
  });
  return { method, body, params: Object.freeze([...params]), queryParams: Object.freeze(queryParams) };
}

export function defineHttpOperation(spec) {
  const identity = Object.freeze({ ...checkedIdentity(spec.identity) });
  if (!['query', 'command'].includes(spec.kind)) throw new TypeError('operation.invalid_kind');
  if (typeof spec.path !== 'string' || !/^\/[A-Za-z0-9/_.:-]*$/.test(spec.path) ||
      (spec.path !== '/' && spec.path.endsWith('/')) || spec.path.includes('//') ||
      spec.path.split('/').some(part => part === '.' || part === '..' || (part.includes(':') && !/^:[A-Za-z_][A-Za-z0-9_]*$/.test(part))))
    throw new TypeError('http.invalid_literal_path');
  const route = checkRoute(spec);
  if (route.method === 'GET' && spec.kind !== 'query') throw new TypeError('http.get_requires_query');
  if (route.method === 'HEAD' && spec.kind !== 'query') throw new TypeError('http.head_requires_query');
  for (const codec of ['encodeInput', 'decodeOutput']) {
    if (typeof spec[codec] !== 'function') throw new TypeError(`operation.missing_${codec}`);
  }
  if (spec.decodeProgress !== undefined && (spec.kind !== 'command' || typeof spec.decodeProgress !== 'function'))
    throw new TypeError('operation.invalid_progress_codec');
  if ((typeof spec.decodeError === 'function') !== (typeof spec.errorStatus === 'function'))
    throw new TypeError('operation.incomplete_error_policy');
  return Object.freeze({ ...spec, ...route, identity });
}

// Decision 5 framework codes, with the status a server sends them under.
const FRAMEWORK = Object.freeze({
  unauthorized: { status: 401, kind: 'unauthenticated', code: 'auth.required' },
  forbidden: { status: 403, kind: 'forbidden', code: 'auth.forbidden' },
  badRequest: { status: 400, kind: 'protocol', code: 'request.bad_request' },
  notFound: { status: 404, kind: 'protocol', code: 'operation.not_found' },
  conflict: { status: 409, kind: 'protocol', code: 'request.conflict' },
  tooManyRequests: { status: 429, kind: 'protocol', code: 'request.rate_limited' },
  unavailable: { status: 503, kind: 'transport', code: 'server.unavailable' },
  internal: { status: 500, kind: 'protocol', code: 'server.internal' },
});

// The precise code refines two classes, as `Contract.Envelope.Framework.failure`: `unavailable` with
// storage.version_ahead is versionAhead, and `conflict` with request.cancelled is cancelled. Without
// the code (no header, or a header the browser may not read), every class keeps its old failure.
function frameworkFailure(name, errorCode, body) {
  if (name === 'unavailable' && errorCode === VERSION_AHEAD) return new CallFailure('versionAhead', VERSION_AHEAD, body);
  if (name === 'conflict' && errorCode === CANCELLED) return cancelled(body);
  const { kind, code } = FRAMEWORK[name];
  return new CallFailure(kind, code, body);
}

// `{"error": "ctor"}` / `{"error": {"tag": ctor, …fields}}` back to the codec's tagged form.
function taggedError(payload) {
  if (typeof payload === 'string') return { tag: payload, value: null };
  if (payload && typeof payload === 'object' && !Array.isArray(payload) && typeof payload.tag === 'string') {
    const { tag, ...rest } = payload;
    const keys = Object.keys(rest);
    return keys.length === 1 && keys[0] === 'value' ? { tag, value: rest.value } : { tag, value: rest };
  }
  return null;
}

// Decision 5 envelope: `{"ok": v}` or `{"error": …}`, no operation metadata in the body.
function decodeEnvelope(operation, status, body, errorCode) {
  const protocol = code => { throw new CallFailure('protocol', code, body); };
  if (Object.hasOwn(body, 'ok')) {
    wireObject(body, ['ok']);
    if (status < 200 || status > 299) protocol('response.status_mismatch');
    return { ok: true, value: operation.decodeOutput(body.ok) };
  }
  wireObject(body, ['error']);
  const tagged = taggedError(body.error);
  if (tagged === null) protocol('response.invalid_error');
  const name = typeof body.error === 'string' && Object.hasOwn(FRAMEWORK, body.error) ? body.error : null;
  const framework = name === null ? null : FRAMEWORK[name];
  // A domain constructor may share a framework code's name; the status tells them apart.
  if (operation.decodeError && !(framework && framework.status === status)) {
    let error = null;
    try { error = operation.decodeError(tagged); } catch (cause) { if (!(cause instanceof CallFailure)) throw cause; }
    if (error !== null) {
      const expected = operation.errorStatus(error);
      if (!Number.isInteger(expected) || expected < 400 || expected > 599 || status !== expected)
        protocol('response.invalid_domain_error');
      return { ok: false, error };
    }
  }
  if (framework && framework.status === status) throw frameworkFailure(name, errorCode, body);
  protocol('response.unknown_error');
}

// Integers stay exact: beyond 2^53 they are bigint in JavaScript and raw JSON text on the wire.
export function stringify(value) {
  return JSON.stringify(value, (_key, item) => {
    if (typeof item !== 'bigint') return item;
    if (typeof JSON.rawJSON !== 'function') throw new CallFailure('decode', 'json.unsafe_number', item.toString());
    return JSON.rawJSON(item.toString());
  });
}
export function parseJson(text) {
  return JSON.parse(text, (_key, value, context) => {
    if (typeof value === 'number' && !Number.isSafeInteger(value) && typeof context?.source === 'string' &&
        /^-?(0|[1-9][0-9]*)$/.test(context.source)) return BigInt(context.source);
    return value;
  });
}
function scalarText(value, code) {
  if (typeof value === 'string' && value.isWellFormed()) return value;
  if (typeof value === 'boolean' || typeof value === 'bigint' ||
      (typeof value === 'number' && Number.isSafeInteger(value))) return String(value);
  throw new CallFailure('decode', code);
}

function pathSegment(value) {
  const text = scalarText(value, 'encode.path_segment');
  if (text === '' || text === '.' || text === '..') throw new CallFailure('decode', 'encode.path_segment');
  return encodeURIComponent(text).replace(/[!'()*]/g, char => '%' + char.charCodeAt(0).toString(16).toUpperCase());
}

function queryString(params, fields, removeFields) {
  const query = new URLSearchParams();
  for (const { name, optional, enumValues } of params) {
    let value = Object.hasOwn(fields, name) ? fields[name] : undefined;
    if (removeFields) delete fields[name];
    if (optional && value?.tag === 'some' && Object.hasOwn(value, 'value')) value = value.value;
    if (value == null || (optional && value?.tag === 'none')) {
      if (optional) continue;
      throw new CallFailure('decode', 'encode.missing_query_parameter', name);
    }
    const text = scalarText(value, 'encode.query_parameter');
    if (enumValues && !enumValues.includes(text)) throw new CallFailure('decode', 'encode.query_enum', name);
    query.append(name, text);
  }
  query.sort();
  const search = query.toString();
  return search ? `?${search}` : '';
}

// Domain results remain values. Transport/authority/protocol failures are CallFailure. `errorCode` is
// the response's `x-leanapp-error` header (or a stream's terminal `code`), when there is one.
export function decodeHttpReply(operation, status, body, errorCode = null) {
  const expected = operation.identity;
  const protocol = code => { throw new CallFailure('protocol', code, body); };
  // Both envelopes are decoded during the transition, so the server can switch on its own.
  if (body && typeof body === 'object' && !Array.isArray(body) && (Object.hasOwn(body, 'ok') || Object.hasOwn(body, 'error')))
    return decodeEnvelope(operation, status, body, errorCode);
  if (body?.tag === 'success' || body?.tag === 'domainError') {
    wireObject(body, ['operation', 'tag', 'value']);
    if (!equalIdentity(body.operation, expected)) protocol('response.operation_mismatch');
    if (body.tag === 'success') {
      if (status !== 200) protocol('response.status_mismatch');
      return { ok: true, value: operation.decodeOutput(body.value) };
    }
    if (!operation.decodeError) protocol('response.unexpected_domain_error');
    const error = operation.decodeError(body.value);
    const expectedStatus = operation.errorStatus(error);
    if (!Number.isInteger(expectedStatus) || expectedStatus < 400 || expectedStatus > 599 || status !== expectedStatus)
      protocol('response.invalid_domain_error');
    return { ok: false, error };
  }
  if (body?.tag === 'incompatible' && status === 409) {
    wireObject(body, ['tag', 'expected', 'received']);
    if (!equalIdentity(body.received, expected)) protocol('response.operation_mismatch');
    checkedIdentity(body.expected);
    throw new CallFailure('incompatible', 'contract.incompatible', body);
  }
  if (body?.tag === 'unauthenticated' && status === 401) throw new CallFailure('unauthenticated', 'auth.required');
  if (body?.tag === 'forbidden' && status === 403) throw new CallFailure('forbidden', 'auth.forbidden');
  if (body?.tag === 'decode' && status === 400) throw new CallFailure('decode', 'server.decode', body.errors);
  if (body?.tag === 'protocol' && status >= 400 && status <= 599) {
    if (typeof body.code !== 'string') throw new CallFailure('decode', 'decode.string', body.code);
    if (status === 503 && body.code === VERSION_AHEAD) throw new CallFailure('versionAhead', VERSION_AHEAD, body);
    if (status === 409 && body.code === CANCELLED) throw cancelled(body);
    protocol(body.code);
  }
  protocol('response.unknown_envelope');
}

// Streamed command replies. Both framings carry the same frames: `progress` (the operation's progress
// value) until one terminal `result` or `error` (`{status, body}` of the buffered reply, plus the
// optional `code` of its `x-leanapp-error` header).
//   SSE     `text/event-stream`      event: progress / data: <json>, frames separated by a blank line
//   NDJSON  `application/x-ndjson`   one `{"event": "progress", "data": <json>}` object per line
// Unknown events are ignored. Progress is decoded with the operation's codec before `onProgress`
// sees it; after an abort no further progress is delivered and the call fails as cancelled.
const STREAMS = Object.freeze({ 'text/event-stream': 'sse', 'application/x-ndjson': 'ndjson' });

async function readCommandStream(operation, response, onProgress, signal, framing) {
  const protocol = (code, detail) => { throw new CallFailure('protocol', code, detail); };
  if (response.status !== 200 || !response.body?.getReader) protocol('response.invalid_stream');
  const reader = response.body.getReader();
  const stop = () => { void reader.cancel().catch(() => {}); };
  signal?.addEventListener('abort', stop, { once: true });
  const decoder = new TextDecoder();
  // One frame; returns the decoded reply for a terminal frame.
  function deliver(kind, payload) {
    if (kind === 'progress') {
      onProgress(operation.decodeProgress(payload));
      return;
    }
    const coded = payload !== null && typeof payload === 'object' && Object.hasOwn(payload, 'code');
    wireObject(payload, coded ? ['status', 'body', 'code'] : ['status', 'body']);
    const { status, body } = payload, code = coded ? payload.code : null;
    if ((coded && typeof code !== 'string') ||
        (kind === 'result' ? status !== 200 : !Number.isInteger(status) || status < 400 || status > 599))
      protocol('response.invalid_event_status', payload);
    return decodeHttpReply(operation, status, body, code);
  }
  const parse = text => {
    try { return parseJson(text); }
    catch (cause) { throw new CallFailure('decode', 'response.invalid_event_json', cause); }
  };
  let event = '', data = [];
  // One line of the stream; returns the decoded reply once a terminal frame completes.
  function line(text) {
    if (framing === 'ndjson') {
      if (text.trim() === '') return;
      const frame = parse(text);
      wireObject(frame, ['event', 'data']);
      if (typeof frame.event !== 'string') protocol('response.invalid_event', frame);
      return ['progress', 'result', 'error'].includes(frame.event) ? deliver(frame.event, frame.data) : undefined;
    }
    if (text === '') {
      const kind = event, value = data.join('\n');
      event = ''; data = [];
      if (!['progress', 'result', 'error'].includes(kind) || value === '') return;
      return deliver(kind, parse(value));
    }
    if (text.startsWith(':')) return;
    const colon = text.indexOf(':');
    const field = colon < 0 ? text : text.slice(0, colon);
    let value = colon < 0 ? '' : text.slice(colon + 1);
    if (value.startsWith(' ')) value = value.slice(1);
    if (field === 'event') event = value;
    if (field === 'data') data.push(value);
  }
  let buffer = '';
  try {
    for (;;) {
      if (signal?.aborted) throw cancelled();
      let chunk;
      try { chunk = await reader.read(); }
      catch (cause) {
        if (signal?.aborted) throw cancelled();
        throw new CallFailure('transport', 'response.stream_failed', cause);
      }
      if (signal?.aborted) throw cancelled();
      buffer += chunk.done ? decoder.decode() : decoder.decode(chunk.value, { stream: true });
      let start = 0;
      while (start < buffer.length) {
        const end = buffer.slice(start).search(/[\r\n]/);
        if (end < 0) break;
        const at = start + end;
        if (!chunk.done && buffer[at] === '\r' && at + 1 === buffer.length) break;
        const text = buffer.slice(start, at);
        start = at + (buffer[at] === '\r' && buffer[at + 1] === '\n' ? 2 : 1);
        const terminal = line(text);
        if (signal?.aborted) throw cancelled();
        if (terminal !== undefined) return terminal;
      }
      buffer = buffer.slice(start);
      if (chunk.done) {
        // An NDJSON stream may end its last line without a newline; an SSE event needs its blank line.
        if (framing === 'ndjson' && buffer !== '') {
          const terminal = line(buffer);
          if (signal?.aborted) throw cancelled();
          if (terminal !== undefined) return terminal;
        }
        protocol('response.missing_terminal_event');
      }
    }
  } finally {
    signal?.removeEventListener('abort', stop);
    stop();
    reader.releaseLock();
  }
}

export function createHttpClient({ operations, baseURL = '', fetch: fetchImpl = globalThis.fetch } = {}) {
  if (typeof fetchImpl !== 'function') throw new TypeError('fetch implementation required');
  if (baseURL !== '') {
    const url = new URL(baseURL);
    if (!['http:', 'https:'].includes(url.protocol) || url.username || url.password ||
        url.search || url.hash || url.pathname !== '/') throw new TypeError('HTTP baseURL must be an origin');
    baseURL = url.origin;
  }
  const registry = new Map(), paths = new Set();
  for (const spec of operations) {
    const operation = defineHttpOperation(spec), key = identityKey(operation.identity);
    if (registry.has(key)) throw new TypeError('operation.duplicate_identity');
    const route = `${operation.method} ${operation.path}`;
    if (paths.has(route)) throw new TypeError('http.ambiguous_path');
    registry.set(key, operation); paths.add(route);
  }
  return Object.freeze({
    async call(identity, input, { signal, onProgress } = {}) {
      checkedIdentity(identity);
      const operation = registry.get(identityKey(identity));
      if (!operation) {
        const named = [...registry.values()].find(candidate =>
          candidate.identity.namespace === identity.namespace && candidate.identity.name === identity.name);
        if (named) throw new CallFailure('incompatible', 'contract.incompatible', {
          expected: named.identity, received: identity,
        });
        throw new CallFailure('protocol', 'operation.not_found');
      }
      const wire = operation.encodeInput(input);
      const fields = wire && typeof wire === 'object' && !Array.isArray(wire) ? { ...wire } : null;
      if (operation.params.length > 0 && fields === null) throw new CallFailure('decode', 'encode.path_fields');
      if (operation.queryParams.length > 0 && fields === null) throw new CallFailure('decode', 'encode.query_fields');
      const path = operation.path.split('/').map(part => {
        if (!part.startsWith(':')) return part;
        const name = part.slice(1);
        const value = Object.hasOwn(fields, name) ? fields[name] : undefined;
        delete fields[name];
        return pathSegment(value);
      }).join('/');
      const search = queryString(operation.queryParams, fields, operation.body === 'plain');
      const url = `${baseURL}${path}${search}`;
      const init = { method: operation.method };
      if (bodyMethods.includes(operation.method)) {
        init.headers = { 'content-type': 'application/json' };
        init.body = operation.body === 'envelope'
          ? stringify({ operation: operation.identity, kind: operation.kind, input: wire })
          : stringify(fields ?? wire);
      }
      const wantsProgress = onProgress !== undefined;
      if (wantsProgress) {
        if (typeof onProgress !== 'function' || !operation.decodeProgress)
          throw new CallFailure('protocol', 'operation.progress_unavailable');
        init.headers = { ...init.headers, accept: 'text/event-stream, application/json' };
      }
      // An already-aborted call never reaches the network.
      if (signal?.aborted) throw cancelled(signal.reason ?? null);
      let response;
      try {
        response = await fetchImpl(url, { ...init, signal, credentials: 'same-origin', redirect: 'error' });
      } catch (cause) {
        if (signal?.aborted) throw cancelled(cause);
        throw new CallFailure('transport', 'request.failed', cause);
      }
      const media = response.headers?.get?.('content-type')?.split(';')[0].trim().toLowerCase();
      const framing = Object.hasOwn(STREAMS, media ?? '') ? STREAMS[media] : null;
      if (framing !== null) {
        if (!wantsProgress) {
          void response.body?.cancel().catch(() => {});
          throw new CallFailure('protocol', 'response.unexpected_stream');
        }
        return readCommandStream(operation, response, onProgress, signal, framing);
      }
      let body;
      try {
        if (typeof response.text === 'function') {
          const text = await response.text();
          body = operation.method === 'HEAD' && text === '' && response.status >= 200 && response.status <= 299
            ? { ok: null } : parseJson(text);
        } else body = await response.json();
      }
      catch (cause) {
        if (signal?.aborted) throw cancelled(cause);
        throw new CallFailure('decode', 'response.invalid_json', cause);
      }
      if (signal?.aborted) throw cancelled();
      return decodeHttpReply(operation, response.status, body, response.headers?.get?.(ERROR_CODE_HEADER) ?? null);
    },
  });
}
