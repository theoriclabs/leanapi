import TestsCore.GoldenViews
open LeanDb.Model LeanApi.Core GoldenViews
-- Every external capability an endpoint uses is listed with it.
def undeclared : Api := [post .authenticated "/runs" SimulateKernel]
