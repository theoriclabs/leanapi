import TestsCore.GoldenViews
open LeanDb.Model LeanApi.Core GoldenViews
-- A principal-scoped view never goes out to anyone: its rows belong to their owner.
def leaky : Api := [publish .public "/r/:id" SavedUserRun]
