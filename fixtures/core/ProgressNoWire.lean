import TestsCore.SimApp
open LeanDb.Model LeanApi.Core SimApp
-- The runtime streams a capability's progress to the client: it needs a wire codec.
structure Whisper
instance : ExternalCap Whisper where
  Request := Unit
  Response := Unit
  Progress := Subject
  Failure := Unit
  timeoutMs := 1000
def listen : Op SimError Unit := do
  let _ ← External.run Whisper ()
  pure ()
derive_operation listen
