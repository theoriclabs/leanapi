import LeanContract
import LeanContract.Envelope
import LeanContract.Http
import LeanContract.Route
import LeanContract.Codegen
import LeanContract.Browser

/-! `LeanContract` is server-free: the import closure of `import LeanContract` and of every other
portable module of the library (the envelope, HTTP codecs, routes, client generation and the LeanJS
bridge) is `LeanContract`, `LeanOntology` and Lean's own libraries (`Lean`, `Init`, `Std`). It
needs no `LeanDb.Model`, so none may enter. No LeanAPI module (`Core`, `Http`, `Runtime`, `Auth`,
`Native`, `Publication`), no LeanDB backend (`Native`, `Postgres`), no `LeanCrypto`, SQLite or
socket module, and no LeanReact, LeanJS or LeanApp module may appear.

Run from the repository root: `lake env lean scripts/ContractClosure.lean`. It fails (exit 1) when
a forbidden module enters the closure, when a `LeanContract/*.lean` file is not covered by the
imports above, or when the one adapter (`LeanContract.Generate`, which converts LeanAPI's
`PublicOperation` for existing callers) reaches anything beyond the pure publication data it
converts. -/

namespace ContractClosure
open Lean

/-- Packages a portable contract module may import. -/
def allowedRoots : List Name := [`LeanContract, `LeanOntology, `Lean, `Init, `Std]

def isAllowed (m : Name) : Bool := allowedRoots.any fun root => root == m || root.isPrefixOf m

/-- Modules outside the allowed packages: each one is a server (or other package) import. -/
def foreign (modules : Array Name) : Array Name := modules.filter (!isAllowed ·)

/-- Library modules outside the portable closure, each with the exact modules its closure may add.
`LeanContract.Generate` converts `PublicOperation`s, so it may reach only that publication data. -/
def adapters : List (Name × List Name) :=
  [(`LeanContract.Generate,
    [`LeanApi.Publication.Context, `LeanApi.Publication.Capability, `LeanApi.Publication.Binding])]

-- The checks themselves: every server family is foreign, and the toolchain and the two packages are not.
#guard (foreign #[`Init.Prelude, `Std.Data.HashMap, `Lean.Data.Json, `LeanContract.Http, `LeanOntology.Codec]).isEmpty
#guard foreign #[`LeanApi.Core, `LeanApi.Http.Server, `LeanApi.Runtime.Server, `LeanApi.Auth.Jwt,
    `LeanApi.Native.App, `LeanApi.Publication.Binding, `LeanDb.Model, `LeanDb.Native, `LeanDb.Postgres,
    `LeanCrypto, `LeanSqlite, `Sqlite, `LeanReact.Domain, `LeanJS, `LeanApp, `Lake] ==
  #[`LeanApi.Core, `LeanApi.Http.Server, `LeanApi.Runtime.Server, `LeanApi.Auth.Jwt,
    `LeanApi.Native.App, `LeanApi.Publication.Binding, `LeanDb.Model, `LeanDb.Native, `LeanDb.Postgres,
    `LeanCrypto, `LeanSqlite, `Sqlite, `LeanReact.Domain, `LeanJS, `LeanApp, `Lake]
#guard !isAllowed `LeanContractX && !isAllowed `LeanOntologyServer

/-- The module name of a `.lean` file under `root`. -/
def moduleOf (root file : System.FilePath) : Name :=
  let relative := System.FilePath.mk (file.toString.drop (root.toString.length + 1)).toString
  (relative.withExtension "").components.foldl Name.mkStr .anonymous

#guard moduleOf "/repo" "/repo/LeanContract/Codegen.lean" == `LeanContract.Codegen

/-- Every module of the `LeanContract` library (`globs = ["LeanContract", "LeanContract.+"]`). -/
def libraryModules (root : System.FilePath) : IO (Array Name) := do
  let files ← (root / "LeanContract").walkDir
  let nested := files.filter (·.extension == some "lean") |>.map (moduleOf root)
  return (#[`LeanContract] ++ nested).qsort (·.toString < ·.toString)

end ContractClosure

open Lean ContractClosure in
run_cmd do
  let modules := (← getEnv).header.moduleNames
  let leaked := foreign modules
  unless leaked.isEmpty do
    throwError "LeanContract is not server-free; its closure imports {leaked.size} forbidden modules: {leaked}"
  -- The repository root is the parent of `scripts/`.
  let script ← IO.FS.realPath (← getFileName)
  let some root := script.parent.bind (·.parent) | throwError "cannot locate the repository root from {script}"
  let library ← libraryModules root
  let adapterNames := adapters.map (·.1)
  let uncovered := library.filter fun m => !modules.contains m && !adapterNames.contains m
  unless uncovered.isEmpty do
    throwError "LeanContract modules not covered by this check (import them above): {uncovered}"
  -- Each adapter may add exactly its declared modules to the portable closure, nothing else.
  initSearchPath (← findSysroot)
  for (adapter, permitted) in adapters do
    unless library.contains adapter do throwError "adapter {adapter} is not a LeanContract module"
    let env ← importModules #[{ module := adapter }] {} (loadExts := false)
    let added := foreign env.header.moduleNames
    let unexpected := added.filter (!permitted.contains ·)
    unless unexpected.isEmpty do
      throwError "{adapter} reaches modules beyond the publication data it converts: {unexpected}"
    logInfo m!"{adapter} (adapter for LeanAPI callers): adds only {added}"
  let count (root : Name) := (modules.filter fun m => root == m || root.isPrefixOf m).size
  logInfo m!"LeanContract closure: {modules.size} modules, zero server imports \
    ({count `LeanContract} LeanContract, {count `LeanOntology} LeanOntology, the rest Lean, Init and Std; \
    {library.size - adapters.length} of {library.size} library modules checked here, the other is the adapter above)"
