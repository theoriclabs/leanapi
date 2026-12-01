import TestsCore.SimApp
open LeanDb.Model LeanApi.Core SimApp
-- External work is a command: a read-only operation cannot call it.
def peek (draft : RunDraft) : ReadOp SimError Unit := do
  let _ ← External.run SimEngine draft
  pure ()
