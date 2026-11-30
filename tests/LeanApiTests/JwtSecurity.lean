import LeanApi

/-! JWT verification hardening, key rotation, and constant-time comparison (THE-284). -/

namespace Tests.JwtSecurity

open LeanApi LeanApi.Test Lean

def key : ByteArray := "0123456789abcdef0123456789abcdef".toUTF8
def key2 : ByteArray := "fedcba9876543210fedcba9876543210".toUTF8
def key3 : ByteArray := "a-third-key-of-thirty-two-bytes!".toUTF8
def pol : Jwt.Policy := { key, issuer := some "leanapi", audience := some "games" }
def now : Nat := 1_800_000_000
def exp : Nat := now + 600

def claims (extra : List (String × Json) := []) : Json :=
  Json.mkObj ([("sub", .str "alice"), ("iss", .str "leanapi"), ("aud", .str "games"),
    ("iat", Json.num (now - 10 : Nat)), ("exp", Json.num exp)] ++ extra)

def b64 (s : String) : String := LeanCrypto.Base64Url.encode s.toUTF8

/-- A token over literal header and payload texts (duplicate keys, odd JSON),
    signed with `k`. -/
def rawSigned (header payload : String) (k : ByteArray := key) : String :=
  let h := b64 header
  let b := b64 payload
  s!"{h}.{b}.{LeanCrypto.Base64Url.encode (LeanCrypto.hmacSha256 k s!"{h}.{b}".toUTF8)}"

def hs256 : String := "{\"alg\":\"HS256\",\"typ\":\"JWT\"}"
def payloadText : String := (claims).compress

def errOf (r : Except Jwt.JwtError Json) : Option Jwt.JwtError :=
  match r with | .error e => some e | .ok _ => none

def malformed (r : Except Jwt.JwtError Json) : Bool :=
  match r with | .error (.malformed _) => true | _ => false

def flip (b : ByteArray) (i : Nat) (mask : UInt8 := 1) : ByteArray := b.set! i (b.get! i ^^^ mask)

def decode! (s : String) : ByteArray := (LeanCrypto.Base64Url.decode s).getD .empty

def run : TestM Unit := do
  let good := Jwt.sign key claims
  let v (p : Jwt.Policy := pol) (n : Nat := now) (t : String) := Jwt.verify p n t
  section_ "JWT: algorithm is the verifier's, never the header's" do
    check "baseline token verifies" (v (t := good)).isOk
    for alg in ["none", "None", "NONE", "nOnE"] do
      let h := b64 s!"\{\"alg\":\"{alg}\"}"
      let unsigned := s!"{h}.{b64 payloadText}."
      checkEq s!"alg {alg}, no signature" (errOf (v (t := unsigned))) (some (.algorithm alg))
      checkEq s!"alg {alg}, HMAC signature" (errOf (v (t := rawSigned s!"\{\"alg\":\"{alg}\"}" payloadText)))
        (some (.algorithm alg))
    for alg in ["HS512", "HS384", "RS256", "ES256", "PS256", "hs256", "HS256 ", ""] do
      checkEq s!"alg {repr alg} rejected" (errOf (v (t := rawSigned s!"\{\"alg\":\"{alg}\"}" payloadText)))
        (some (.algorithm alg))
    for bad in ["1", "[\"HS256\"]", "null", "{\"a\":\"HS256\"}", "true"] do
      checkEq s!"non-string alg {bad}" (errOf (v (t := rawSigned s!"\{\"alg\":{bad}}" payloadText)))
        (some (.algorithm "(not a string)"))
    checkEq "missing alg" (errOf (v (t := rawSigned "{\"typ\":\"JWT\"}" payloadText))) (some (.algorithm "(missing)"))
    -- Algorithm confusion: an RS256 header, HMAC'd with the (public-looking) key.
    checkEq "alg confusion RS256+HMAC" (errOf (v (t := rawSigned "{\"alg\":\"RS256\",\"typ\":\"JWT\"}" payloadText)))
      (some (.algorithm "RS256"))
    check "configured alg other than HS256 refuses everything"
      (match errOf (v (p := { pol with alg := "HS512" }) (t := good)) with | some (.algorithm _) => true | _ => false)
    check "configured alg none refuses everything"
      (match errOf (v (p := { pol with alg := "none" }) (t := s!"{b64 "{\"alg\":\"none\"}"}.{b64 payloadText}.")) with
        | some (.algorithm _) => true | _ => false)
    check "crit rejected" (malformed (v (t := rawSigned "{\"alg\":\"HS256\",\"crit\":[\"exp\"]}" payloadText)))

  section_ "JWT: tampering" do
    let parts := good.splitOn "."
    let h := parts[0]!
    let b := parts[1]!
    let s := parts[2]!
    let hb := decode! h
    let j := (hs256.toList.idxOf 'J')
    let h' := LeanCrypto.Base64Url.encode (flip hb j)
    checkEq "header bit flip (typ JWT→KWT)" (errOf (v (t := s!"{h'}.{b}.{s}"))) (some .signature)
    let bb := decode! b
    let i := (payloadText.toList.idxOf 'l')   -- inside "alice"
    let b' := LeanCrypto.Base64Url.encode (flip bb i)
    checkEq "payload bit flip" (errOf (v (t := s!"{h}.{b'}.{s}"))) (some .signature)
    let sb := decode! s
    checkEq "signature first-bit flip" (errOf (v (t := s!"{h}.{b}.{LeanCrypto.Base64Url.encode (flip sb 0)}"))) (some .signature)
    checkEq "signature last-bit flip" (errOf (v (t := s!"{h}.{b}.{LeanCrypto.Base64Url.encode (flip sb 31 128)}"))) (some .signature)
    checkEq "truncated signature" (errOf (v (t := s!"{h}.{b}.{LeanCrypto.Base64Url.encode (sb.extract 0 31)}"))) (some .signature)
    checkEq "signature by another key" (errOf (v (t := Jwt.sign key2 claims))) (some .signature)
    checkEq "payload swapped from another token" (errOf (v (t := s!"{h}.{(Jwt.sign key (claims [("sub", .str "bob")])).splitOn "." |>.getD 1 ""}.{s}"))) (some .signature)

  section_ "JWT: time claims and clock skew boundaries" do
    -- default skew 30 s (`leeway`)
    checkEq "policy skew" pol.skew 30
    check "exp: now = exp + skew - 1 accepted" (v (n := exp + 29) (t := good)).isOk
    checkEq "exp: now = exp + skew rejected" (errOf (v (n := exp + 30) (t := good))) (some .expired)
    let nbf := now + 100
    let tn := Jwt.sign key (claims [("nbf", Json.num nbf)])
    check "nbf: now = nbf - skew accepted" (v (n := nbf - 30) (t := tn)).isOk
    checkEq "nbf: now = nbf - skew - 1 rejected" (errOf (v (n := nbf - 31) (t := tn))) (some .notYetValid)
    -- clockSkewSec 0: exact instants
    let p0 : Jwt.Policy := { pol with clockSkewSec := some 0 }
    check "skew 0: one second before exp" (v (p := p0) (n := exp - 1) (t := good)).isOk
    checkEq "skew 0: at exp" (errOf (v (p := p0) (n := exp) (t := good))) (some .expired)
    check "skew 0: at nbf" (v (p := p0) (n := nbf) (t := tn)).isOk
    checkEq "skew 0: one second before nbf" (errOf (v (p := p0) (n := nbf - 1) (t := tn))) (some .notYetValid)
    -- the `leeway` name still configures it
    let p5 : Jwt.Policy := { pol with leeway := 5 }
    check "leeway 5: exp + 4" (v (p := p5) (n := exp + 4) (t := good)).isOk
    checkEq "leeway 5: exp + 5" (errOf (v (p := p5) (n := exp + 5) (t := good))) (some .expired)
    checkEq "clockSkewSec wins over leeway" (errOf (v (p := { pol with leeway := 100, clockSkewSec := some 0 }) (n := exp) (t := good)))
      (some .expired)
    checkEq "policy → config skew" (({ pol with leeway := 7 } : Jwt.Policy).config.clockSkewSec) 7
    let ti := Jwt.sign key (claims [("iat", Json.num (now + 31 : Nat))])
    checkEq "iat beyond skew in the future" (errOf (v (t := ti))) (some .issuedInFuture)
    check "iat within skew" (v (t := Jwt.sign key (claims [("iat", Json.num (now + 30 : Nat))]))).isOk
    check "exp as string" (malformed (v (t := Jwt.sign key (claims [("exp", .str s!"{exp}")]))))
    check "nbf as bool" (malformed (v (t := Jwt.sign key (claims [("nbf", .bool true)]))))
    check "iat as null" (malformed (v (t := Jwt.sign key (claims [("iat", .null)]))))
    check "fractional exp truncates" (v (t := rawSigned hs256 s!"\{\"aud\":\"games\",\"exp\":{exp}.5,\"iss\":\"leanapi\"}")).isOk
    checkEq "missing exp" (errOf (v (t := Jwt.sign key (Json.mkObj [("iss", .str "leanapi"), ("aud", .str "games")]))))
      (some (.missingClaim "exp"))
    check "exp optional when configured" (v (p := { pol with requireExp := false })
      (t := Jwt.sign key (Json.mkObj [("iss", .str "leanapi"), ("aud", .str "games")]))).isOk

  section_ "JWT: issuer, audience, subject types" do
    checkEq "iss mismatch" (errOf (v (t := Jwt.sign key (claims [("iss", .str "evil")])))) (some .issuer)
    checkEq "iss missing" (errOf (v (t := rawSigned hs256 s!"\{\"aud\":\"games\",\"exp\":{exp}}"))) (some .issuer)
    check "iss not a string" (malformed (v (t := Jwt.sign key (claims [("iss", Json.num 1)]))))
    check "iss not a string, issuer not configured" (malformed (v (p := { key }) (t := Jwt.sign key (claims [("iss", Json.arr #[.str "leanapi"])]))))
    check "iss case matters" (errOf (v (t := Jwt.sign key (claims [("iss", .str "LeanApi")]))) == some .issuer)
    checkEq "aud mismatch" (errOf (v (t := Jwt.sign key (claims [("aud", .str "other")])))) (some .audience)
    check "aud array containing" (v (t := Jwt.sign key (claims [("aud", Json.arr #[.str "x", .str "games"])]))).isOk
    checkEq "aud array not containing" (errOf (v (t := Jwt.sign key (claims [("aud", Json.arr #[.str "x", .str "y"])])))) (some .audience)
    checkEq "aud empty array" (errOf (v (t := Jwt.sign key (claims [("aud", Json.arr #[])])))) (some .audience)
    checkEq "aud missing" (errOf (v (t := rawSigned hs256 s!"\{\"iss\":\"leanapi\",\"exp\":{exp}}"))) (some .audience)
    check "aud array with a non-string" (malformed (v (t := Jwt.sign key (claims [("aud", Json.arr #[.str "games", Json.num 1])]))))
    check "aud an object" (malformed (v (t := Jwt.sign key (claims [("aud", Json.mkObj [("games", .bool true)])]))))
    let multi : Jwt.Policy := { key, audiences := ["api", "games"] }
    check "audiences list: one matches" (v (p := multi) (t := Jwt.sign key (claims [("aud", .str "api")]))).isOk
    checkEq "audiences list: none matches" (errOf (v (p := multi) (t := Jwt.sign key (claims [("aud", .str "web")])))) (some .audience)
    check "no audience configured: aud unchecked" (v (p := { key }) (t := Jwt.sign key (claims [("aud", .str "anything")]))).isOk
    check "sub not a string" (malformed (v (t := Jwt.sign key (claims [("sub", Json.num 42)]))))
    check "jti not a string" (malformed (v (t := Jwt.sign key (claims [("jti", Json.arr #[])]))))
    check "kid not a string (single-key policy)" (malformed (v (t := rawSigned "{\"alg\":\"HS256\",\"kid\":7}" payloadText)))
    check "kid ignored by a single-key policy" (v (t := Jwt.signWithKid key "whatever" claims)).isOk

  section_ "JWT: malformed encodings and shapes" do
    let parts := good.splitOn "."
    let h := parts[0]!
    let b := parts[1]!
    let s := parts[2]!
    let cases : List (String × String) := [
      ("empty token", ""),
      ("one segment", h),
      ("two segments", s!"{h}.{b}"),
      ("four segments", s!"{good}.{s}"),
      ("trailing dot", s!"{good}."),
      ("tok..x", s!"{good}..x"),
      ("leading dot", s!".{good}"),
      ("empty header", s!".{b}.{s}"),
      ("empty payload", s!"{h}..{s}"),
      ("empty signature", s!"{h}.{b}."),
      ("padding on signature", s!"{good}="),
      ("padding on header", s!"{h}=.{b}.{s}"),
      ("plus in signature", s!"{h}.{b}.{(s.drop 1).toString}+"),
      ("slash in payload", s!"{h}.{b}/.{s}"),
      ("trailing newline", s!"{good}\n"),
      ("trailing space", s!"{good} "),
      ("leading space", s!" {good}"),
      ("inner whitespace", s!"{h}. {b}.{s}"),
      ("CRLF inside", s!"{h}.{b}\r\n.{s}"),
      ("non-canonical trailing bits", s!"{h}.{b}.{(s.dropEnd 1).toString}B"),
      ("impossible length", s!"{h}.{b}.{s}AA"),
      ("non-ASCII", s!"{h}.{b}.{s}é")]
    for (name, t) in cases do
      check s!"{name} → malformed" (malformed (v (t := t))) s!"{repr (errOf (v (t := t)))}"
    check "header is an array" (malformed (v (t := rawSigned "[\"HS256\"]" payloadText)))
    check "header is a string" (malformed (v (t := rawSigned "\"HS256\"" payloadText)))
    check "header is not JSON" (malformed (v (t := rawSigned "{alg:HS256}" payloadText)))
    check "header with trailing garbage" (malformed (v (t := rawSigned (hs256 ++ "x") payloadText)))
    check "header with a second object" (malformed (v (t := rawSigned (hs256 ++ "{}") payloadText)))
    let notUtf8 := LeanCrypto.Base64Url.encode (ByteArray.mk #[0xff, 0xfe, 0x7b])
    check "header not UTF-8" (malformed (v (t := s!"{notUtf8}.{b}.{s}")))
    check "payload is an array" (malformed (v (t := rawSigned hs256 "[1,2]")))
    check "payload is a number" (malformed (v (t := rawSigned hs256 "1800000000")))
    check "payload with trailing garbage" (malformed (v (t := rawSigned hs256 (payloadText ++ " x"))))
    check "payload nested too deep" (malformed (v (t := rawSigned hs256
      s!"\{\"aud\":\"games\",\"iss\":\"leanapi\",\"exp\":{exp},\"x\":{String.join (List.replicate 40 "[")}{String.join (List.replicate 40 "]")}}")))

  section_ "JWT: duplicate keys" do
    check "duplicate alg in header" (malformed (v (t := rawSigned "{\"alg\":\"HS256\",\"alg\":\"HS256\"}" payloadText)))
    check "duplicate alg none/HS256" (malformed (v (t := rawSigned "{\"alg\":\"none\",\"alg\":\"HS256\"}" payloadText)))
    check "duplicate kid" (malformed (v (t := rawSigned "{\"alg\":\"HS256\",\"kid\":\"a\",\"kid\":\"b\"}" payloadText)))
    let dupSub := s!"\{\"sub\":\"alice\",\"aud\":\"games\",\"iss\":\"leanapi\",\"exp\":{exp},\"sub\":\"admin\"}"
    check "duplicate sub claim" (malformed (v (t := rawSigned hs256 dupSub)))
    let dupExp := s!"\{\"aud\":\"games\",\"iss\":\"leanapi\",\"exp\":{exp},\"exp\":9999999999}"
    check "duplicate exp claim" (malformed (v (t := rawSigned hs256 dupExp)))
    let escaped := s!"\{\"sub\":\"alice\",\"aud\":\"games\",\"iss\":\"leanapi\",\"exp\":{exp},\"s\\u0075b\":\"admin\"}"
    check "duplicate through a \\u escape" (malformed (v (t := rawSigned hs256 escaped)))
    let nested := s!"\{\"aud\":\"games\",\"iss\":\"leanapi\",\"exp\":{exp},\"roles\":\{\"a\":1,\"a\":2}}"
    check "duplicate in a nested object" (malformed (v (t := rawSigned hs256 nested)))
    let sameAtTwoLevels := s!"\{\"aud\":\"games\",\"iss\":\"leanapi\",\"exp\":{exp},\"x\":\{\"exp\":1}}"
    check "same key at two levels is fine" (v (t := rawSigned hs256 sameAtTwoLevels)).isOk
    checkEq "scanner: duplicate" (Jwt.jsonShape "{\"a\":1,\"b\":{\"c\":[1,{\"d\":1,\"d\":2}]}}") (.duplicate "d")
    checkEq "scanner: keys in strings are not keys" (Jwt.jsonShape "{\"a\":\"{\\\"a\\\":1,\\\"a\\\":2}\",\"b\":[\"a\",\"a\"]}") .ok
    checkEq "scanner: escaped quote in key" (Jwt.jsonShape "{\"a\\\"\":1,\"a\":2}") .ok
    checkEq "scanner: siblings may repeat keys" (Jwt.jsonShape "[{\"a\":1},{\"a\":2}]") .ok
    checkEq "scanner: depth 32 ok" (Jwt.jsonShape (String.join (List.replicate 32 "[") ++ String.join (List.replicate 32 "]"))) .ok
    checkEq "scanner: depth 33 refused" (Jwt.jsonShape (String.join (List.replicate 33 "[") ++ String.join (List.replicate 33 "]"))) .tooDeep

  section_ "JWT: key sets and rotation" do
    let cfg : Jwt.VerifierConfig := { issuer := some "leanapi", audience := some "games" }
    let both : Jwt.KeySet := ⟨[("2026-11", key2), ("2026-10", key)]⟩
    let vk (ks : Jwt.KeySet) (t : String) (c : Jwt.VerifierConfig := cfg) := Jwt.verifyWithKeySet ks c now t
    let tOld := Jwt.signWithKid key "2026-10" claims
    let tNew := Jwt.signWithKid key2 "2026-11" claims
    check "new key verifies" (vk both tNew).isOk
    check "old key still valid while in the set" (vk both tOld).isOk
    let rotated : Jwt.KeySet := ⟨[("2026-11", key2)]⟩
    checkEq "removed key rejected" (errOf (vk rotated tOld)) (some (.unknownKid "2026-10"))
    checkEq "unknown kid" (errOf (vk both (Jwt.signWithKid key "2025-01" claims))) (some (.unknownKid "2025-01"))
    checkEq "signed with key A, labelled kid B" (errOf (vk both (Jwt.signWithKid key "2026-11" claims))) (some .signature)
    checkEq "missing kid, several keys" (errOf (vk both (Jwt.sign key claims))) (some (.unknownKid "(missing)"))
    check "missing kid, one key" (vk rotated (Jwt.sign key2 claims)).isOk
    checkEq "missing kid refused when configured" (errOf (vk rotated (Jwt.sign key2 claims) { cfg with missingKid := .reject }))
      (some (.unknownKid "(missing)"))
    check "missing kid, tryAll" (vk both (Jwt.sign key claims) { cfg with missingKid := .tryAll }).isOk
    checkEq "missing kid, tryAll, foreign key" (errOf (vk both (Jwt.sign key3 claims) { cfg with missingKid := .tryAll }))
      (some .signature)
    check "non-string kid" (malformed (vk both (rawSigned "{\"alg\":\"HS256\",\"kid\":[\"2026-10\"]}" payloadText)))
    checkEq "weak key in the set" (errOf (vk ⟨[("a", key), ("b", "short".toUTF8)]⟩ tOld)) (some .weakKey)
    check "empty key set" (match errOf (vk ⟨[]⟩ tOld) with | some (.keySet _) => true | _ => false)
    check "duplicate kid in the set" (match errOf (vk ⟨[("a", key), ("a", key2)]⟩ tOld) with | some (.keySet _) => true | _ => false)
    check "empty kid in the set" (match errOf (vk ⟨[("", key)]⟩ tOld) with | some (.keySet _) => true | _ => false)
    checkEq "key sets check alg too" (errOf (vk both (rawSigned "{\"alg\":\"none\",\"kid\":\"2026-10\"}" payloadText)))
      (some (.algorithm "none"))
    checkEq "key sets check claims too" (errOf (vk both (Jwt.signWithKid key "2026-10" (claims [("aud", .str "x")]))))
      (some .audience)
    checkEq "key set skew from config" (errOf (Jwt.verifyWithKeySet both { cfg with clockSkewSec := 0 } exp tOld))
      (some .expired)
    check "key set skew boundary" (Jwt.verifyWithKeySet both { cfg with clockSkewSec := 0 } (exp - 1) tOld).isOk
    -- rotation behind an authenticator, without a restart
    let ref ← IO.mkRef both
    let auth := jwtBearerKeySet ref.get cfg (fun c => pure (c.getObjValAs? String "sub").toOption) (pure now)
    let svc := Service.ofRouter (Router.build! [Route.get "/me" (requireAuth auth fun who _ => pure (Res.text who))])
    checkEq "keyset bearer: old key" (← get svc "/me" [("Authorization", s!"Bearer {tOld}")]).body "alice"
    checkEq "keyset bearer: new key" (← get svc "/me" [("Authorization", s!"Bearer {tNew}")]).body "alice"
    ref.set rotated
    checkEq "keyset bearer: old key after rotation" (← get svc "/me" [("Authorization", s!"Bearer {tOld}")]).status 401
    checkEq "keyset bearer: new key after rotation" (← get svc "/me" [("Authorization", s!"Bearer {tNew}")]).status 200
    let h := (Jwt.sign key claims).splitOn "." |>.headD ""
    checkEq "sign keeps its header" (String.fromUTF8? (decode! h)) (some "{\"alg\":\"HS256\",\"typ\":\"JWT\"}")

  section_ "constant-time equality" do
    check "equal" (secureEq "s3cret-token" "s3cret-token")
    check "differ in the first byte" (!secureEq "s3cret-token" "t3cret-token")
    check "differ in the last byte" (!secureEq "s3cret-token" "s3cret-tokeo")
    check "different lengths" (!secureEq "s3cret-token" "s3cret-token-longer")
    check "empty vs empty" (secureEq "" "")
    check "empty vs non-empty" (!secureEq "" "a")
    check "non-empty vs empty" (!secureEq "a" "")
    check "prefix" (!secureEq "s3cret" "s3cret-token")
    check "extension" (!secureEq "s3cret-token" "s3cret")
    check "unicode equal" (secureEq "pässwörd" "pässwörd")
    check "unicode NFC vs NFD differ" (!secureEq "é" "é")
    check "bytes" (secureEqBytes (ByteArray.mk #[0, 1, 2]) (ByteArray.mk #[0, 1, 2]))
    check "bytes, trailing zero" (!secureEqBytes (ByteArray.mk #[0, 1, 2]) (ByteArray.mk #[0, 1, 2, 0]))
    check "alias" (constantTimeEqStr "x" "x" && !constantTimeEqStr "x" "y")
    -- the primitive underneath stops at a length mismatch: documented, and why digests are compared
    check "constantTimeEq: lengths differ" (!LeanCrypto.constantTimeEq "abc".toUTF8 "abcd".toUTF8)

  section_ "static bearer tokens" do
    let tok ← Tokens.generate
    let other ← Tokens.generate
    let auth := Tokens.staticBearer [(tok, "ops"), ("", "nobody"), (other, "deploy")]
    let svc := Service.ofRouter (Router.build! [Route.get "/me" (requireAuth auth fun who _ => pure (Res.text who))])
    checkEq "static: first token" (← get svc "/me" [("Authorization", s!"Bearer {tok}")]).body "ops"
    checkEq "static: second token" (← get svc "/me" [("Authorization", s!"Bearer {other}")]).body "deploy"
    checkEq "static: wrong token" (← get svc "/me" [("Authorization", "Bearer nope")]).status 401
    checkEq "static: prefix of a token" (← get svc "/me" [("Authorization", s!"Bearer {(tok.dropEnd 1).toString}")]).status 401
    checkEq "static: missing" (← get svc "/me").status 401
    checkEq "matchStatic over digests" (Tokens.matchStatic [(LeanCrypto.sha256 "a".toUTF8, 1), (LeanCrypto.sha256 "b".toUTF8, 2)] "b")
      (some 2)
    checkEq "matchStatic: first match wins" (Tokens.matchStatic [(LeanCrypto.sha256 "a".toUTF8, 1), (LeanCrypto.sha256 "a".toUTF8, 2)] "a")
      (some 1)

end Tests.JwtSecurity
