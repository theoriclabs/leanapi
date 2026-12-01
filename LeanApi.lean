import LeanApi.Util.Base64
import LeanApi.Util.Url
import LeanApi.Http.Response
import LeanApi.Http.Request
import LeanApi.Http.Router
import LeanApi.Http.Extract
import LeanApi.Http.Middleware
import LeanApi.Auth.Basic
import LeanApi.Runtime.Blocking
import LeanApi.Runtime.Server
import LeanApi.Runtime.TestClient
import LeanApi.Auth.Jwt
import LeanApi.Auth.Tokens
import LeanApi.Proofs.Scoped
import LeanApi.Http.OpenApi
import LeanApi.Http.Features
import LeanApi.Http.Multipart
import LeanApi.Http.Typed
import LeanApi.Http.Idempotency
import LeanApi.Http.Endpoint
import LeanApi.Http.Listen
import LeanApi.Http.DbEndpoint
import LeanApi.Http.DbProblem
import LeanApi.Props

/-! # `LeanApi`: the HTTP toolkit (not the authoring surface)

This umbrella imports the HTTP toolkit, the runtime, auth and the proof kernel. It imports none
of `LeanApi.Core`, `LeanApi.Native` or `LeanApi.Publication`, so it is not where an application
starts. The one canonical path (docs/CANONICAL_API.md, golden spec L5 and §4.2):

* author with `import LeanApi.Core` (`Op`/`ReadOp`, `Rule`/`validate`, `def api : Api := [...]`
  with `publish`/`post`/`get <audience>` entries), and
* serve with `import LeanApi.Native` (`app% Name where … api := api`).

Surface C below (`LeanApi.Api σ` and `api!`, `Http/{Typed,OpenApi,Multipart,Listen,DbProblem}`)
is deprecated for new code; Surface B (`LeanApi.DbApi`, `Http/DbEndpoint`) is kept only as the
proved bridge (`Http/DbContract`). The other `Http/*`, `Auth/*`, `Runtime/*` modules are internal:
dependencies of the canonical path, not authoring surfaces. -/
