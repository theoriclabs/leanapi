import TestsCore.GoldenViews
open LeanDb.Model LeanApi.Core GoldenViews GoldenViews.Benchmarks
-- Evidence (the `.readOnly` partition `Benchmarks`) is written only by the unpublished seeder.
def RetractEvidence (viewer : Viewer) (run : Ref KernelRun) : Op SimError Unit := do
  let ⟨_⟩ ← validate viewer.mayRun
  let some row ← KernelRun.find run | throw .forbidden
  KernelRun.delete row
def writes : Api := [post .authenticated "/evidence/:run/retract" RetractEvidence]
