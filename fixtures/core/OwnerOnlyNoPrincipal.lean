import TestsCore.GoldenViews
open LeanDb.Model LeanApi.Core GoldenViews
-- `.ownerOnly` binds the caller to the view's owner column; this view declares none.
def ownerless : Api := [publish .ownerOnly "/seed/:slug" PlaygroundSeed]
