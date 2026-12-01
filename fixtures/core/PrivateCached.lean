import TestsCore.GoldenViews
open LeanDb.Model LeanApi.Core GoldenViews
-- An owner's response must never sit in a shared cache.
def cachedPrivate : Api := [publish .ownerOnly "/r/:id" SavedUserRun (cache := .publicETag)]
