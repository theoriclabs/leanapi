import TestsNative.ExternalCapApi
import LeanApi.Native

-- `SimulateKernel` calls `External.run SimEngine`, and no `ExternalImpl SimEngine` instance is in
-- scope: the app cannot serve it, so `app%` refuses to compile.
app% MissingExternalImpl where
  authentication := gateway ExtLab.Viewer
  api := ExtLab.api
