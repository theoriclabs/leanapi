import LeanApi.Core

open LeanApi.Core Ontology

-- Even present and optional forms of secrets must lack a URL codec.
example : True := by
  fail_if_success have _ : PathParam Password := inferInstance
  fail_if_success have _ : PathParam PasswordHash := inferInstance
  fail_if_success have _ : PathParam Email := inferInstance
  fail_if_success have _ : PathParam (Disclosure String) := inferInstance
  fail_if_success have _ : QueryParam Password := inferInstance
  fail_if_success have _ : QueryParam PasswordHash := inferInstance
  fail_if_success have _ : QueryParam Email := inferInstance
  fail_if_success have _ : QueryParam (Option Email) := inferInstance
  fail_if_success have _ : QueryParam (Disclosure String) := inferInstance
  trivial

#guard (QueryParam.decodeQuery (α := Option Nat) none).toOption == some none
#guard (QueryParam.decodeQuery (α := Option Nat) (some "")).isOk == false
#guard (QueryParam.encodeQuery (some (9007199254740993 : Nat))) == some "9007199254740993"
#guard (PathParam.decodePath (α := Bool) "false").toOption == some false
