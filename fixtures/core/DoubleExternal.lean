import TestsCore.SimApp
open LeanDb.Model LeanApi.Core SimApp
-- One external call per operation.
def simulateTwice (draft : RunDraft) : Op SimError Unit := do
  let _ ← External.run SimEngine draft
  let _ ← External.run SimEngine { draft with source := draft.source ++ " again" }
  pure ()
derive_operation simulateTwice
