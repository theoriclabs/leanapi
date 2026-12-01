import LeanContract.Codegen
import LeanApi.Publication.Binding

/-! # Client generation for LeanAPI publications (adapter)

`emitClient` over LeanAPI's `PublicOperation`, with the signature LeanAPI's native layer and
lean-react already call. It only converts each `PublicOperation` into the portable
`ClientOperation` and calls `LeanContract.Codegen`, which holds the whole generator.

This is the one module of the `LeanContract` library outside the server-free closure: it imports
`LeanApi.Publication.Binding` (pure publication data: `PublicOperation`, `HttpBinding`,
`PublicMetadata`) for that conversion. `scripts/ContractClosure.lean` checks that this stays its
only server import; new client code imports `LeanContract.Codegen` instead. -/
namespace Contract.Generate
open LeanApi.Publication

/-- The portable description of a published operation. -/
def ClientOperation.ofPublic (op : PublicOperation) : ClientOperation where
  operation := op.operation
  path := op.http.path
  maxBodyBytes := op.http.maxBodyBytes
  describePolicy := op.metadata.describePolicy

/-- `runtime` is the import path of `engine/LeanContract` relative to `out`;
`manifestPath` must match the server's `ServerConfig.manifestPath`. Progress schemas of `Unit` are
no stream; a query's progress schema is refused. -/
def emitClient (ops : List PublicOperation) (codecs : Http.Codecs) (statuses : List Http.ErrorStatus)
    (out : System.FilePath) (runtime : String := "../../engine/LeanContract")
    (manifestPath : String := "/api/manifest") (routes : List ClientRoute := [])
    (manifestOverride : Option Lean.Json := none)
    (progressSchemas : List (OperationId × Ontology.WireSchema) := []) : IO Unit :=
  -- A server that serves explicit routes passes its own manifest, so the stale-bundle check compares exact bytes.
  emit { operations := ops.map ClientOperation.ofPublic, codecs, statuses, routes, progressSchemas,
         manifest := manifestOverride.getD (PublicOperation.manifest ops), manifestPath, runtime } out

end Contract.Generate
