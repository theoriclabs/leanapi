import TestsCore.SimApp
open LeanDb.Model LeanApi.Core SimApp
-- Only the runtime builds a gateway actor: `Viewer`'s constructor is private to its module.
def forged (s : Subject) : Viewer := ⟨s, true, true⟩
def forgedByName (s : Subject) : Viewer := { subject := s, allowed := true, emailVerified := true }
def forgedByConstructor (s : Subject) : Viewer := Viewer.mk s true true
