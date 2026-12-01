import TestsCore.SimApp
open LeanDb.Model LeanApi.Core SimApp
-- The same rule when the write is in a branch: the `do` notation binds the code after the `if`
-- as a join point ahead of it, and publication still orders the write before the call.
def acceptThenRun (viewer : Viewer) (draft : RunDraft) (accept : Bool) : Op SimError Unit := do
  if accept then
    let now ← Clock.now
    let _ ← TosAcceptance.insert { owner := viewer.subject, version := currentTos, acceptedAt := now }
  let _ ← External.run SimEngine draft
  pure ()
derive_operation acceptThenRun
