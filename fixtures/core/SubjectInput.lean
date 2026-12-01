import TestsCore.SimApp
open LeanDb.Model LeanApi.Core SimApp
-- A subject comes only from verified claims: `Subject` has no request codec.
def runsOf (owner : Subject) : Op SimError Unit := pure ()
derive_operation runsOf
