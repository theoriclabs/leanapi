import TestsCore.GoldenViews
open LeanDb.Model LeanApi.Core GoldenViews
-- `.public` serves anyone, so the operation cannot take a signed-in actor.
def mismatch : Api := [post .public "/tos" AcceptTos]
