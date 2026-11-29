import LeanApi.Http.Invalidation
import LeanApi.Runtime.TestClient

namespace HttpWireChecks

open LeanApi LeanApi.Http Std Std.Http Std.Http.Internal Std.Async

private def check (ok : Bool) (message : String) : IO Unit :=
  unless ok do throw (IO.userError message)

private def waitFor (client : Mock.Client) (marker : String) (initial : String := "") : Async String := do
  let mut received := initial
  repeat
    if (received.splitOn marker).length > 1 then return received
    let timeout ← Selector.sleep 2000
    let bytes ← Selectable.one #[
      .case client.getRecvChan.recvSelector pure,
      .case timeout (fun _ => throw (IO.userError s!"wire timeout waiting for {marker}: {received}"))]
    let some bytes := bytes | throw (IO.userError s!"wire closed before {marker}")
    received := received ++ (String.fromUTF8? bytes).getD ""

def run : IO Unit := do
  let subscribed ← IO.mkRef ([] : List (Option String × List String))
  let notifications ← Std.CloseableChannel.new (α := EntityRevision) none
  let released ← Std.CloseableChannel.new (α := Unit) (some 1)
  let events : InvalidationEvents :=
    { publicEntities := ["Public"]
      authenticatedEntities := fun req =>
        pure (if req.header? "authorization" == some "fixture" then .ok ["Private"]
          else .error (Problem.make 401))
      feed := { subscribe := fun req names => do
        subscribed.modify (· ++ [(req.header? "authorization", names)])
        return { recv := notifications.sync.recv, close := do
          notifications.close
          discard <| released.trySend () } } }
  let service := Service.ofRouter (Router.build! [events.route])
  let missing ← Test.get service "/_lean/events"
  let duplicate ← Test.get service "/_lean/events?entities=Public,Public"
  let denied ← Test.get service "/_lean/events?entities=Public,Private"
  let forbidden ← Test.get service "/_lean/events?entities=Unknown" [("authorization", "fixture")]
  check (missing.status == 400 && duplicate.status == 400 && denied.status == 401 &&
    forbidden.status == 403 && (← subscribed.get).isEmpty) "invalid/unauthorized streams do not subscribe"
  let handler := Std.Http.Server.Handler.ofFn fun request => do
    let req ← match decodeHead request.line none with
      | .ok req => pure req
      | .error _ => throw (IO.userError "invalid fixture request")
    let response ← service.app req
    response.toStd (some (← ContextAsync.getContext)) (heartbeatMs := 25)
  let (client, server) ← Mock.new
  Async.block <| ContextAsync.run do
    let connection ← ContextAsync.async <| Std.Http.Server.serveConnection server handler
      { lingeringTimeout := 1000, generateDate := false }
    try
      client.send "GET /_lean/events?entities=Public,Private HTTP/1.1\r\nHost: test\r\nAuthorization: fixture\r\n\r\n".toUTF8
      let initial ← waitFor client ": connected\n\n"
      let response := Test.parseReply initial
      check (response.status == 200 && response.header? "content-type" == some "text/event-stream" &&
        response.header? "cache-control" == some "no-cache" &&
        response.header? "connection" != some "close" &&
        response.header? "x-accel-buffering" == some "no" &&
        response.header? "transfer-encoding" == some "chunked") s!"SSE response headers: {repr response.headers}"
      check ((← subscribed.get) == [(some "fixture", ["Public", "Private"])])
        "one scope-aware subscription for both allowed entities"
      notifications.sync.send ⟨"Unknown", 19⟩
      notifications.sync.send ⟨"Private", 42⟩
      let raw ← waitFor client "event: invalidate\ndata: {\"entity\":\"Private\",\"revision\":42}\n\n" initial
      check ((raw.splitOn "\"Unknown\"").length == 1) "only authorized entity metadata on the wire"
      discard <| waitFor client ": keepalive\n\n" raw
      client.close
      let timeout ← Selector.sleep 2000
      let closed ← Selectable.one #[.case released.recvSelector (fun _ => pure true),
        .case timeout (fun _ => pure false)]
      check closed "the disconnected idle stream releases its subscription"
      await connection
    finally
      client.close
      ContextAsync.cancel .cancel
  IO.println "PASS: SSE framing, heartbeat, authorization and disconnect teardown"

end HttpWireChecks
