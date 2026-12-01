import LeanContract
import LeanContract.Envelope
import LeanContract.Http
import LeanApi.Publication
import LeanApi.Core.Capability
import LeanApi.Core.Flow
import LeanApi.Core.Rule
import LeanApi.Core.Op
import LeanApi.Core.Auth
import LeanApi.Core.Principal
import LeanApi.Core.Publish
import LeanApi.Core.Api
import LeanApi.Core.Memory

/-! # LeanApi.Core: operations and endpoints, portable

`import LeanDb.Model` and `import LeanApi.Core`, then `open LeanDb.Model LeanApi.Core`. No
sockets, SQLite or native code: the import closure is this library, `LeanContract`,
`LeanDb.Model`, `LeanOntology` and Lean, so it compiles with LeanJS too.

```
structure SignedIn where
  private mk ::
  id : Ref Member
  deriving Principal

def Book.onShelf (now : Now) (b : Row Book) : Rule BorrowError (MayBorrow now b) :=
  Rule.check _ .unavailable

def borrow (me : SignedIn) (book : Ref Book) : Op BorrowError (Ref Loan) := do
  let some b ← Book.find book | throw .notFound
  let now ← Clock.now
  let ⟨onShelf⟩ ← validate (Book.onShelf now b)
  …

def api : Api := [
  post "/books/:book/loans" borrow,
  get  "/books/:book"       getBook
]
```

* `LeanApi.Core.Capability` — `ExternalCap C` (typed external work: request, response,
  progress, failure, timeout) and `ExternalOutcome C`.
* `LeanApi.Core.Flow` — the operation IR: `RequestF` embeds LeanDB's `StorageRequest`s and adds
  the clock, authentication and external work; `Flow`, `Flow.run`, `Algebra`; `Resources`
  (LeanDB's `StorageResources` plus `auth`), `portableResources`; `Operation`, `FlowMetadata`,
  `KdfStep`, `CredentialLink`, `RouteInput`.
* `LeanApi.Core.Rule` — `Rule ε p`, `Rule.check`, `Rule.error?`, `validate`: a domain rule
  carries its own failure.
* `LeanApi.Core.Op` — `Op`, `ReadOp`, `ReadOp.validate`, `External.run`, `Clock.now`, `Now`,
  `Principal`, the lifts of `DB`/`Query`, `Op.mapError`, the `Empty` codecs; `require`
  (deprecated since 0.8.0 for `validate`).
* `LeanApi.Core.Auth` — `Password.hash`, `Auth.startSession`, `credential C.profile C.hash`
  (`C.verify`), `deriving Principal`.
* `LeanApi.Core.Principal` — gateway identity: `Subject`, `VerifiedClaims`,
  `ExternalPrincipal`, `deriving ExternalPrincipal`.
* `LeanApi.Core.Publish` — `derive_operation f`: `f.Input`, `f.Requirements`,
  `f.bodyWithResources`, `f.uses`, `f.Progress`, `f.operation`.
* `LeanApi.Core.Api` — `def api : Api := [post "/x" f, get "/y/:id" g]`, `Endpoint`, typed
  `api.f`.
* `LeanApi.Core.Memory` — `LeanApi.Memory`: operations in memory, external calls answered by
  typed mocks (`ExternalMock.of`) in three phases.
* `LeanContract` (operation contracts, codecs, the HTTP envelope, client generation) and
  `LeanApi.Publication` (the application assembly operations publish into) are imported too.

The native server is `LeanApi.Native` (`app% Name where api := api`). -/
