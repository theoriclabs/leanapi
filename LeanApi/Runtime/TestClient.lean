/-
  In-process test transport. Requests go through the real `Std.Http`
  parser and writer via `serveConnection` over a mock transport: no socket,
  but the same framing, limits, HEAD handling, and header validation as
  production. Every test in this repo goes through here.
-/
import LeanApi.Runtime.Server

namespace LeanApi.Test

open Std Std.Http Std.Http.Internal Std.Async

/-- A parsed HTTP/1.1 response. -/
structure Reply where
  status : Nat
  headers : List (String × String)
  body : String
  raw : String
  deriving Repr, Inhabited

def Reply.header? (r : Reply) (name : String) : Option String :=
  (r.headers.find? (·.1 == name.toLower)).map (·.2)

def Reply.json? (r : Reply) : Option Lean.Json := (Lean.Json.parse r.body).toOption

/-- Parse one response from raw bytes (status line, headers, body by
    `Content-Length`). -/
def parseReply (raw : String) : Reply :=
  let (head, body) := match raw.splitOn "\r\n\r\n" with
    | h :: rest => (h, "\r\n\r\n".intercalate rest)
    | [] => ("", "")
  let lines := head.splitOn "\r\n"
  let status := ((lines.headD "").splitOn " ").getD 1 "0" |>.toNat? |>.getD 0
  let headers := (lines.drop 1).filterMap fun l =>
    match l.splitOn ":" with
    | k :: vs@(_ :: _) => some (k.toLower, (":".intercalate vs).trimAscii.toString)
    | _ => none
  { status, headers, body, raw }

/-- The transport settings of the in-process client: the production limits
    (`defaultHttpConfig`) with a short lingering timeout and no `Date`. -/
def testHttpConfig : Std.Http.Config :=
  { defaultHttpConfig with lingeringTimeout := 1000, generateDate := false }

/-- Send raw bytes through a fresh connection served by `handler` (e.g.
    `svc.handlerOn threads`) and collect everything the server writes until it
    closes. The request should say `Connection: close` (`requestWith` does). -/
def sendRawWith (handler : Request Body.Stream → ContextAsync (Response Body.Any)) (raw : ByteArray)
    (remote : Option Net.SocketAddress := none) : IO String := do
  let (client, server) ← Mock.new
  let exts := match remote with
    | some a => Extensions.empty.insert (Std.Http.Server.RemoteAddr.mk a)
    | none => Extensions.empty
  let handler := Std.Http.Server.Handler.ofFn handler
  let out ← Async.block do
    client.send raw
    client.getSendChan.close
    Std.Http.Server.serveConnection server handler testHttpConfig exts |>.run
    let mut acc := ByteArray.empty
    repeat
      match ← client.tryRecv? with
      | some b => acc := acc ++ b
      | none => break
    return acc
  return String.fromUTF8? out |>.getD ""

/-- Send raw bytes through a fresh connection and collect everything the
    server writes until it closes. The request should say `Connection: close`
    (the `request` helper does). -/
def sendRaw (svc : Service) (raw : ByteArray) (remote : Option Net.SocketAddress := none) : IO String :=
  sendRawWith (svc.handler (fun _ => pure ())) raw remote

private def rawRequest (method target : String) (headers : List (String × String)) (body : String) : String :=
  let hs := headers.foldl (fun acc (k, v) => acc ++ s!"{k}: {v}\r\n") ""
  let len := if body.isEmpty && (method == "GET" || method == "HEAD" || method == "OPTIONS" || method == "DELETE")
    then "" else s!"Content-Length: {body.toUTF8.size}\r\n"
  s!"{method} {target} HTTP/1.1\r\nHost: test\r\nConnection: close\r\n{hs}{len}\r\n{body}"

/-- A structured request. -/
def request (svc : Service) (method : String) (target : String)
    (headers : List (String × String) := []) (body : String := "")
    (remote : Option Net.SocketAddress := none) : IO Reply := do
  return parseReply (← sendRaw svc (rawRequest method target headers body).toUTF8 remote)

/-- A structured request through an explicit handler. -/
def requestWith (handler : Request Body.Stream → ContextAsync (Response Body.Any)) (method : String)
    (target : String) (headers : List (String × String) := []) (body : String := "")
    (remote : Option Net.SocketAddress := none) : IO Reply := do
  return parseReply (← sendRawWith handler (rawRequest method target headers body).toUTF8 remote)

def get (svc : Service) (target : String) (headers : List (String × String) := []) : IO Reply :=
  request svc "GET" target headers

def postJson (svc : Service) (target : String) (body : Lean.Json) (headers : List (String × String) := []) : IO Reply :=
  request svc "POST" target (("Content-Type", "application/json") :: headers) body.compress

/-! ## Tiny assertion harness -/

structure Results where
  passed : Nat := 0
  failed : List String := []

abbrev TestM := StateT Results IO

def check (name : String) (ok : Bool) (detail : String := "") : TestM Unit := do
  if ok then modify fun r => { r with passed := r.passed + 1 }
  else
    IO.eprintln s!"  FAIL {name}{if detail.isEmpty then "" else ": " ++ detail}"
    modify fun r => { r with failed := r.failed ++ [name] }

def checkEq [BEq α] [Repr α] (name : String) (got want : α) : TestM Unit :=
  check name (got == want) s!"got {repr got}, want {repr want}"

def section_ (name : String) (t : TestM Unit) : TestM Unit := do
  IO.println s!"• {name}"
  try t catch e => check s!"{name} (exception)" false (toString e)

end LeanApi.Test
