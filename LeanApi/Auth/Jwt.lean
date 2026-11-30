/-
  JWT (RFC 7519) with HS256 (RFC 7515 / 7518 §3.2).

  Verification, in order:
  1. Shape: only base64url characters and dots; exactly three segments
     (`a.b`, `a.b.c.`, `a..b` are malformed).
  2. The header is a JSON object (no duplicate keys, nesting at most
     `maxJsonDepth`) whose `alg` is a string equal to the verifier's
     configured algorithm, which must be `HS256`: the algorithm is never
     chosen by the header. `none` (any case) and every other algorithm are
     rejected before any signature work. `crit` is rejected (no extensions
     understood); `kid`, when present, must be a string.
  3. Every segment is non-empty and strictly base64url (no padding, `+`, `/`,
     whitespace, or non-canonical trailing bits).
  4. The HMAC-SHA256 over `header.payload` equals the signature, compared
     in constant time (`secureEqBytes`). With a `KeySet`, the key is the
     one named by the header's `kid`.
  5. The payload is a JSON object (no duplicate keys). Registered claims
     are type-checked: `exp`, `nbf`, `iat` numbers; `sub`, `iss`, `jti`
     strings; `aud` a string or an array of strings.
  6. Claims, with skew `s` seconds (`clockSkewSec`, alias `leeway`):
     `exp` is required by default and expired when `now ≥ exp + s`; `nbf`
     not yet valid when `now + s < nbf`; `iat` in the future when
     `now + s < iat`; `iss` must equal the configured issuer; `aud` must
     contain a configured audience.

  The claims are then mapped to an actor by an app-supplied function; see
  `jwtBearer` and `jwtBearerKeySet`. Keys shorter than 32 bytes are refused
  (RFC 7518 §3.2).
-/
import LeanApi.Auth.Basic
import LeanCrypto
import Lean.Data.Json

namespace LeanApi.Jwt

open Lean

inductive JwtError where
  | malformed (why : String)
  | algorithm (alg : String)
  | signature
  | expired
  | notYetValid
  | issuedInFuture
  | issuer
  | audience
  | missingClaim (name : String)
  | weakKey
  /-- The header's `kid` names no key of the key set; `"(missing)"` when a
      `kid` was required and absent. -/
  | unknownKid (kid : String)
  /-- The verifier's key set is unusable (empty, empty or repeated `kid`). -/
  | keySet (why : String)
  deriving Repr, BEq

instance : ToString JwtError where
  toString
    | .malformed w => s!"malformed token: {w}"
    | .algorithm a => s!"algorithm not allowed: {a}"
    | .signature => "bad signature"
    | .expired => "token expired"
    | .notYetValid => "token not yet valid"
    | .issuedInFuture => "token issued in the future"
    | .issuer => "wrong issuer"
    | .audience => "wrong audience"
    | .missingClaim n => s!"missing claim {n}"
    | .weakKey => "key shorter than 32 bytes"
    | .unknownKid k => s!"unknown key id {k}"
    | .keySet w => s!"unusable key set: {w}"

/-- The only signing algorithm implemented. -/
def supportedAlg : String := "HS256"

/-- What to do with a token that has no `kid`, when verifying against a
    `KeySet`. -/
inductive MissingKid where
  /-- Always refuse (`unknownKid "(missing)"`). -/
  | reject
  /-- Use the key when the set has exactly one; refuse otherwise. -/
  | requireIfMany
  /-- Accept a signature by any key of the set. -/
  | tryAll
  deriving Repr, BEq, Inhabited

/-- Everything a verifier checks besides the key. -/
structure VerifierConfig where
  /-- The one accepted `alg`; must be `HS256`, the only one implemented. -/
  alg : String := supportedAlg
  issuer : Option String := none
  /-- Accepted audiences: `audience` and `audiences` together; a token is
      accepted when its `aud` contains one of them. None configured: `aud`
      is not checked. -/
  audience : Option String := none
  audiences : List String := []
  /-- Allowed clock skew, seconds. -/
  clockSkewSec : Nat := 30
  requireExp : Bool := true
  /-- Maximum accepted lifetime (`exp - iat`) in seconds, if set. -/
  maxAge : Option Nat := none
  /-- Key sets only: a token without `kid`. -/
  missingKid : MissingKid := .requireIfMany

structure Policy where
  /-- HMAC key; at least 32 bytes. -/
  key : ByteArray
  issuer : Option String := none
  audience : Option String := none
  /-- Allowed clock skew, seconds; `clockSkewSec`, when set, takes precedence. -/
  leeway : Nat := 30
  requireExp : Bool := true
  /-- Maximum accepted lifetime (`exp - iat`) in seconds, if set. -/
  maxAge : Option Nat := none
  /-- The one accepted `alg`; must be `HS256`, the only one implemented. -/
  alg : String := supportedAlg
  /-- More accepted audiences, besides `audience`. -/
  audiences : List String := []
  /-- Allowed clock skew, seconds. The same setting as `leeway` under its
      `VerifierConfig` name; when set, it wins over `leeway`. -/
  clockSkewSec : Option Nat := none

/-- The skew a policy allows: `clockSkewSec`, else `leeway`. -/
def Policy.skew (p : Policy) : Nat := p.clockSkewSec.getD p.leeway

def Policy.config (p : Policy) : VerifierConfig :=
  { alg := p.alg, issuer := p.issuer, audience := p.audience, audiences := p.audiences,
    clockSkewSec := p.skew, requireExp := p.requireExp, maxAge := p.maxAge }

/-- Keys by id, for rotation: sign with the newest, verify with every key
    still listed. Each key is at least 32 bytes; ids are non-empty and
    distinct. -/
structure KeySet where
  keys : List (String × ByteArray)

def KeySet.validate (ks : KeySet) : Except JwtError Unit := do
  if ks.keys.isEmpty then throw (.keySet "no keys")
  let mut seen : List String := []
  for (kid, key) in ks.keys do
    if kid.isEmpty then throw (.keySet "empty kid")
    if seen.contains kid then throw (.keySet s!"kid {kid} appears twice")
    if key.size < 32 then throw .weakKey
    seen := kid :: seen

/-! ## JSON checks before `Json.parse`

`Json.parse` keeps no record of how a document was written. A duplicate key
(`{"sub":"alice","sub":"admin"}`, also through an escape, `"sub"`) is a
classic parser-differential: two verifiers may pick different values. The
toolchain's parser refuses duplicates today; this scan refuses them on its
own, before parsing, and also bounds nesting depth (the parser recurses). -/

/-- Deepest accepted nesting of objects and arrays in a header or payload. -/
def maxJsonDepth : Nat := 32

inductive JsonShape where
  | ok
  | duplicate (key : String)
  | tooDeep
  deriving Repr, BEq

private inductive Frame where
  | obj (keys : Std.HashSet String) (expectKey : Bool)
  | arr

/-- The raw characters of a JSON string after its opening quote, up to the
    closing quote, and the rest. -/
private def scanString : List Char → List Char → Option (List Char × List Char)
  | [], _ => none
  | '\\' :: c :: rest, acc => scanString rest (c :: '\\' :: acc)
  | '"' :: rest, acc => some (acc.reverse, rest)
  | c :: rest, acc => scanString rest (c :: acc)

/-- A raw key's value, unescaped as `Json.parse` does. -/
private def unescapeKey (raw : List Char) : String :=
  let lit := "\"" ++ String.ofList raw ++ "\""
  match Json.parse lit with
  | .ok (.str s) => s
  | _ => String.ofList raw

private def scan : Nat → List Char → List Frame → JsonShape
  | 0, _, _ => .ok
  | _, [], _ => .ok
  | fuel + 1, c :: rest, stack =>
    match c with
    | '"' =>
      match scanString rest [] with
      | none => .ok -- unterminated: `Json.parse` refuses it
      | some (raw, rest') =>
        match stack with
        | .obj keys true :: up =>
          let k := unescapeKey raw
          if keys.contains k then .duplicate k
          else scan fuel rest' (.obj (keys.insert k) false :: up)
        | _ => scan fuel rest' stack
    | '{' => if stack.length ≥ maxJsonDepth then .tooDeep else scan fuel rest (.obj {} true :: stack)
    | '[' => if stack.length ≥ maxJsonDepth then .tooDeep else scan fuel rest (.arr :: stack)
    | '}' | ']' => scan fuel rest stack.tail
    | ',' =>
      match stack with
      | .obj keys _ :: up => scan fuel rest (.obj keys true :: up)
      | _ => scan fuel rest stack
    | _ => scan fuel rest stack

/-- Duplicate keys (in any object, compared after unescaping) and nesting
    deeper than `maxJsonDepth`, in JSON text. Text that is not JSON is
    `.ok` here and left to `Json.parse`. -/
def jsonShape (s : String) : JsonShape :=
  let cs := s.toList
  scan (cs.length + 1) cs []

/-! ## Verification -/

private def isB64UrlOrDot (c : Char) : Bool :=
  c.isAlphanum || c == '-' || c == '_' || c == '.'

private def segment (s : String) (what : String) : Except JwtError ByteArray := do
  if s.isEmpty then throw (.malformed s!"{what} is empty")
  match LeanCrypto.Base64Url.decode s with
  | some b => .ok b
  | none => .error (.malformed s!"{what} is not base64url")

private def jsonObj (b : ByteArray) (what : String) : Except JwtError Json := do
  let some s := String.fromUTF8? b | .error (.malformed s!"{what} is not UTF-8")
  match jsonShape s with
  | .duplicate k => throw (.malformed s!"duplicate key {k} in {what}")
  | .tooDeep => throw (.malformed s!"{what} nests deeper than {maxJsonDepth}")
  | .ok => pure ()
  match Json.parse s with
  | .ok j@(.obj _) => .ok j
  | .ok _ => .error (.malformed s!"{what} is not an object")
  | .error _ => .error (.malformed s!"{what} is not JSON")

private def numClaim (claims : Json) (name : String) : Except JwtError (Option Int) :=
  match claims.getObjVal? name with
  | .error _ => .ok none
  | .ok v => match v.getInt? with
    | .ok i => .ok (some i)
    | .error _ =>
      -- NumericDate may carry a fraction; truncate
      match v.getNum? with
      | .ok n => .ok (some (n.mantissa / (10 ^ n.exponent : Nat)))
      | .error _ => .error (.malformed s!"{name} is not a number")

private def strClaim (claims : Json) (name : String) : Except JwtError (Option String) :=
  match claims.getObjVal? name with
  | .error _ => .ok none
  | .ok (.str s) => .ok (some s)
  | .ok _ => .error (.malformed s!"{name} is not a string")

private def audClaim (claims : Json) : Except JwtError (Option (List String)) :=
  match claims.getObjVal? "aud" with
  | .error _ => .ok none
  | .ok (.str a) => .ok (some [a])
  | .ok (.arr xs) => some <$> xs.toList.mapM fun
    | .str a => .ok a
    | _ => .error (.malformed "aud has a non-string entry")
  | .ok _ => .error (.malformed "aud is not a string or an array")

/-- The header's `kid`: `none` when absent; malformed when not a string. -/
private def kidOf (header : Json) : Except JwtError (Option String) :=
  match header.getObjVal? "kid" with
  | .error _ => .ok none
  | .ok (.str k) => .ok (some k)
  | .ok _ => .error (.malformed "kid is not a string")

/-- The verification steps shared by `verify` and `verifyWithKeySet`.
    `keysFor` picks the candidate keys from the header (never the algorithm). -/
private def verifyWith (cfg : VerifierConfig) (keysFor : Json → Except JwtError (List ByteArray))
    (now : Nat) (token : String) : Except JwtError Json := do
  if cfg.alg != supportedAlg then throw (.algorithm s!"{cfg.alg} (configured; only {supportedAlg} is implemented)")
  unless token.all isB64UrlOrDot do throw (.malformed "token has characters outside base64url")
  let [h, b, s] := token.splitOn "." | throw (.malformed "expected three segments")
  let header ← jsonObj (← segment h "header") "header"
  let alg ← match header.getObjVal? "alg" with
    | .ok (.str a) => pure a
    | .ok _ => throw (.algorithm "(not a string)")
    | .error _ => throw (.algorithm "(missing)")
  if alg != cfg.alg then throw (.algorithm alg)
  if (header.getObjVal? "crit").isOk then throw (.malformed "crit header not supported")
  let payload ← segment b "payload"
  let sig ← segment s "signature"
  let keys ← keysFor header
  let input := s!"{h}.{b}".toUTF8
  -- Every candidate key is tried (no early exit on a match).
  let ok := keys.foldl (fun acc k => secureEqBytes sig (LeanCrypto.hmacSha256 k input) || acc) false
  unless ok do throw .signature
  let claims ← jsonObj payload "payload"
  let exp? ← numClaim claims "exp"
  let nbf? ← numClaim claims "nbf"
  let iat? ← numClaim claims "iat"
  let _ ← strClaim claims "sub"
  let _ ← strClaim claims "jti"
  let iss? ← strClaim claims "iss"
  let aud? ← audClaim claims
  let now : Int := now
  let skew : Int := cfg.clockSkewSec
  match exp? with
  | some exp => if now ≥ exp + skew then throw .expired
  | none => if cfg.requireExp then throw (.missingClaim "exp")
  if let some nbf := nbf? then
    if now + skew < nbf then throw .notYetValid
  if let some iat := iat? then
    if now + skew < iat then throw .issuedInFuture
  if let some maxAge := cfg.maxAge then
    match iat?, exp? with
    | some iat, some exp => if exp - iat > maxAge then throw (.malformed "lifetime exceeds maxAge")
    | _, _ => throw (.missingClaim "iat")
  if let some iss := cfg.issuer then
    if iss? != some iss then throw .issuer
  let accepted := cfg.audience.toList ++ cfg.audiences
  unless accepted.isEmpty do
    let auds := aud?.getD []
    unless auds.any accepted.contains do throw JwtError.audience
  return claims

/-- Verify `token` at unix time `now` (seconds) with the policy's single key;
    return the claims object. A `kid` in the header is ignored (but must be a
    string). -/
def verify (p : Policy) (now : Nat) (token : String) : Except JwtError Json := do
  if p.key.size < 32 then throw .weakKey
  verifyWith p.config (fun header => do let _ ← kidOf header; pure [p.key]) now token

private def keysFor (ks : KeySet) (missing : MissingKid) (header : Json) :
    Except JwtError (List ByteArray) := do
  match ← kidOf header with
  | some kid =>
    match ks.keys.lookup kid with
    | some k => pure [k]
    | none => throw (.unknownKid kid)
  | none =>
    match missing with
    | .reject => throw (.unknownKid "(missing)")
    | .requireIfMany =>
      if ks.keys.length == 1 then pure (ks.keys.map (·.2)) else throw (.unknownKid "(missing)")
    | .tryAll => pure (ks.keys.map (·.2))

/-- Verify `token` against a key set: the header's `kid` selects the key
    (`cfg.missingKid` decides about tokens without one). The key set is
    validated first: a short key is `.weakKey`, a bad set `.keySet`. -/
def verifyWithKeySet (ks : KeySet) (cfg : VerifierConfig) (now : Nat) (token : String) :
    Except JwtError Json := do
  ks.validate
  verifyWith cfg (keysFor ks cfg.missingKid) now token

private def signHeader (key : ByteArray) (header claims : Json) : String :=
  let h := LeanCrypto.Base64Url.encode header.compress.toUTF8
  let b := LeanCrypto.Base64Url.encode claims.compress.toUTF8
  let sig := LeanCrypto.Base64Url.encode (LeanCrypto.hmacSha256 key s!"{h}.{b}".toUTF8)
  s!"{h}.{b}.{sig}"

/-- Sign claims with HS256. For issuing tokens in tests and simple apps. -/
def sign (key : ByteArray) (claims : Json) : String :=
  signHeader key (Json.mkObj [("alg", .str "HS256"), ("typ", .str "JWT")]) claims

/-- Sign claims with HS256 under key id `kid` (for `KeySet` verification). -/
def signWithKid (key : ByteArray) (kid : String) (claims : Json) : String :=
  signHeader key (Json.mkObj [("alg", .str "HS256"), ("kid", .str kid), ("typ", .str "JWT")]) claims

/-- Seconds since the Unix epoch. -/
def unixNow : IO Nat := do
  let ts ← Std.Time.Timestamp.now
  return ts.toSecondsSinceUnixEpoch.val.toNat

end LeanApi.Jwt

namespace LeanApi

/-- A bearer authenticator over a JWT verification function. -/
private def jwtBearerWith (verify : Nat → String → Except Jwt.JwtError Lean.Json)
    (toActor : Lean.Json → IO (Option actor)) (clock : IO Nat) (realm : String) : Authenticator actor where
  challenge := s!"Bearer realm=\"{realm}\""
  run req := do
    match req.header? "authorization" with
    | none => return .error .missing
    | some v =>
      if ((v.trimAscii.toString.splitOn " ").headD "").toLower != "bearer" then return .error .missing
      match bearerToken? req with
      | none => return .error (.invalid "malformed bearer token")
      | some tok =>
        match verify (← clock) tok with
        | .error e => return .error (.invalid (toString e))
        | .ok claims =>
          match ← toActor claims with
          | some a => return .ok a
          | none => return .error (.invalid "unknown subject")

/-- A bearer authenticator that accepts HS256 JWTs under `policy` and maps
    verified claims to an actor with `toActor` (which may consult the
    database, e.g. to check the subject still exists). `clock` defaults to
    the system clock. -/
def jwtBearer (policy : Jwt.Policy) (toActor : Lean.Json → IO (Option actor))
    (clock : IO Nat := Jwt.unixNow) (realm : String := "api") : Authenticator actor :=
  jwtBearerWith (Jwt.verify policy) toActor clock realm

/-- `jwtBearer` over a key set, selected by `kid`. `keys` is read for every
    request (e.g. from an `IO.Ref`), so keys rotate without a restart;
    `pure ks` for a fixed set. -/
def jwtBearerKeySet (keys : IO Jwt.KeySet) (cfg : Jwt.VerifierConfig := {})
    (toActor : Lean.Json → IO (Option actor))
    (clock : IO Nat := Jwt.unixNow) (realm : String := "api") : Authenticator actor where
  challenge := s!"Bearer realm=\"{realm}\""
  run req := do
    let ks ← keys
    (jwtBearerWith (Jwt.verifyWithKeySet ks cfg) toActor clock realm).run req

end LeanApi
