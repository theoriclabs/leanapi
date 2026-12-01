import LeanApi.Native

/-! AU-4 (`docs/runtime_auth_audit.md`): the native authored-authentication preparation compares
passwords, stored hashes and CSRF digests with `LeanApi.secureEq` (SHA-256 digests compared in
constant time), never `==` or the length-revealing `LeanCrypto.constantTimeEq`. These checks
pin the observable semantics: exact matches only (no prefix, extension, or empty/absent
confusion), and a prepared verdict that is bound to its profile, password and stored hash. -/

namespace AuthStorageChecks
open LeanApi LeanApi.Native

private def check (condition : Bool) (label : String) : IO Unit :=
  unless condition do throw (IO.userError s!"AU-4: {label}")

private def password (text : String) : IO Ontology.Password :=
  match Ontology.Password.parse text with
  | .ok value => pure value
  | .error _ => throw (IO.userError s!"fixture password {text}")

def run : IO Unit := do
  -- Optional secrets: both absent, or both present and equal.
  check (Auth.secureEqOption none none) "absent = absent"
  check (Auth.secureEqOption (some "abc") (some "abc")) "equal present values"
  check (!Auth.secureEqOption (some "abc") none) "present ≠ absent"
  check (!Auth.secureEqOption none (some "")) "absent ≠ empty"
  check (!Auth.secureEqOption (some "") none) "empty ≠ absent"
  check (!Auth.secureEqOption (some "abc") (some "abd")) "last byte differs"
  check (!Auth.secureEqOption (some "abc") (some "abcd")) "extension"
  check (!Auth.secureEqOption (some "abcd") (some "abc")) "prefix"
  -- Prepared hashes: the exact password only.
  let horse ← password "correct horse battery staple"
  let session ← Auth.prepareSession ""
  let prepared := Auth.Preparation.create [(horse, "hash-1")] [] session
  check (prepared.hashOf horse == some "hash-1") "hashOf: the exact password"
  check (prepared.hashOf (← password "correct horse battery stapl") == none) "hashOf: a prefix is not the password"
  check (prepared.hashOf (← password "correct horse battery staples") == none) "hashOf: an extension is not the password"
  check (prepared.hashOf (← password "correct horse battery staplf") == none) "hashOf: same length, last byte differs"
  let two := Auth.Preparation.create [(horse, "hash-1"), (← password "another password here", "hash-2")] [] session
  check (two.hashOf (← password "another password here") == some "hash-2") "hashOf: every prepared password is compared"
  -- Verdicts: bound to the profile, the password and the stored hash; a refused verification
  -- never becomes an acceptance.
  let stored ← hashPassword horse.value
  let dummy ← hashPassword "the dummy hash of an unknown account"
  let accepted ← Auth.verifyPrepared (some "7") horse (some stored) dummy
  check accepted.accepted "the right password verifies"
  let verdicts := Auth.Preparation.create [] [accepted] session
  check (verdicts.verdict "7" horse (some stored)) "verdict: same profile, password and stored hash"
  check (!verdicts.verdict "8" horse (some stored)) "verdict: another profile"
  check (!verdicts.verdict "7" (← password "correct horse battery stapl") (some stored)) "verdict: a prefix of the password"
  check (!verdicts.verdict "7" (← password "correct horse battery staples") (some stored)) "verdict: an extension"
  check (!verdicts.verdict "7" horse (some (stored ++ "x"))) "verdict: the credential changed since preparation"
  check (!verdicts.verdict "7" horse none) "verdict: the credential disappeared"
  let wrong ← Auth.verifyPrepared (some "7") (← password "wrong password but long") (some stored) dummy
  check (!wrong.accepted) "a wrong password does not verify"
  let refused := Auth.Preparation.create [] [wrong] session
  check (!refused.verdict "7" (← password "wrong password but long") (some stored)) "verdict: a refused verification"
  -- Decision 2: an unknown account verifies against the dummy hash and is never accepted.
  let unknown ← Auth.verifyPrepared none horse none dummy
  check (!unknown.accepted) "an unknown account is never accepted"
  -- CSRF: the digest of the presented token, compared in constant time.
  let token ← Tokens.generate
  let other ← Tokens.generate
  let csrf := fun (value : String) => ({ headers := [("x-csrf-token", value)] } : Req)
  check ((Auth.csrfGuard (Tokens.digest token) (csrf token)) matches .ok ()) "CSRF: the issued token"
  check ((Auth.csrfGuard (Tokens.digest token) (csrf other)) matches .error .forbidden) "CSRF: another token"
  check ((Auth.csrfGuard (Tokens.digest token) {}) matches .error .forbidden) "CSRF: missing header"
  IO.println "PASS: AU-4 constant-time secrets in native authored authentication (hashes, verdicts, CSRF)"

end AuthStorageChecks
