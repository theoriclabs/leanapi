import TestsCore.SimApp
open LeanDb.Model LeanApi.Core SimApp
-- The external call runs outside the writer transaction: no write may come before it.
def recordFirst (viewer : Viewer) (draft : RunDraft) : Op SimError Unit := do
  let now ← Clock.now
  let _ ← UserRun.insert
    { owner := viewer.subject, hardware := draft.hardware, dsl := draft.dsl, source := draft.source,
      output := { status := .simOnly, simulatorSha := "", cycles := 0 }, createdAt := now }
  let _ ← External.run SimEngine draft
  pure ()
derive_operation recordFirst
