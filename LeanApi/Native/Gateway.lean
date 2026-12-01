import LeanApi.Native.External
import LeanApi.Core.Principal
import LeanApi.Auth.Basic
import LeanApi.Auth.Tokens

/-! # Gateway identity: `app% … authentication := gateway Viewer`

An app whose users sign in at a gateway (an identity provider at the edge) keeps no password
or session table. The gateway forwards each request with a shared secret, the signed-in user's
id and the claims it verified, as headers. The runtime checks the secret in constant time,
turns the user id into the opaque `Subject` (`Tokens.digest userId`), and builds the app's
`ExternalPrincipal` actor from the claims (`ExternalPrincipal.trusted`): nothing in a request
body, path or query string can name an actor.

* A request with no gateway headers is anonymous: an `Option Viewer` actor is `none`, a
  `Viewer` actor is `401`.
* Any gateway header with a missing or wrong secret is `401`, as is a user id that is empty,
  longer than 256 characters or repeated, a repeated claim header, or claims that do not
  describe an actor (`ExternalPrincipal.trusted` is `none`).
* The secret comes from the runtime configuration (`GatewayConfig`, `LEANAPP_GATEWAY_SECRET`).
  An empty secret verifies nothing, so every signed-in route answers `401`: fail closed.

The gateway is responsible for its own sign-in and for refusing cross-site requests that carry
its cookie; the app sees only what the gateway asserted.

Every gateway route carries its SQLite program and its PostgreSQL endpoint, and a command that
calls `External.run` runs in three phases on both (`LeanApi.Native.External`): the gateway's
identity is a function of the request, so it is resolved in the snapshot, and again in the
commit, with the same result. -/
namespace LeanApi.Native
open LeanApi LeanDb LeanApi.Core

/-- A `Subject` column is a plain TEXT column holding the digest, so a principal-scoped view
(`principal := owner`) filters and indexes on it natively, matching its `SqlScalar` evidence. -/
instance : LeanDb.ColCodec Subject :=
  LeanDb.Native.textCodec (fun digest => pure (Trusted.subject digest)) Subject.digest

/-- How the gateway forwards identity. Supplied at runtime, never by the domain. -/
structure GatewayConfig where
  /-- The shared secret the gateway sends in `secretHeader`. Empty: nothing verifies. -/
  secret : String := ""
  secretHeader : String := "x-gateway-secret"
  /-- The signed-in user's id (hashed into the `Subject`). -/
  subjectHeader : String := "x-gateway-user"
  /-- `(claim, header)`: the verified claim `claim` (an `ExternalPrincipal` field) arrives in
  `header`. HTTP header names are case-insensitive, so the claim names are listed here rather
  than derived from the headers. -/
  claimHeaders : List (String × String) := []

/-- `LEANAPP_GATEWAY_SECRET` overrides the configured secret. -/
def GatewayConfig.configure (config : GatewayConfig) : IO GatewayConfig := do
  match ← IO.getEnv "LEANAPP_GATEWAY_SECRET" with
  | some secret => return { config with secret }
  | none => return config

/-- The claims the gateway verified for `req`: `none` for an anonymous request (no gateway
header at all); `.error` when what it presents does not verify. -/
def GatewayConfig.verify (config : GatewayConfig) (req : Req) : Except Unit (Option VerifiedClaims) := do
  let secrets := req.headerAll config.secretHeader
  let users := req.headerAll config.subjectHeader
  if secrets.isEmpty && users.isEmpty then return none
  if config.secret.isEmpty then throw ()
  let [secret] := secrets | throw ()
  unless secureEq secret config.secret do throw ()
  match users with
  | [] => return none
  | [user] =>
    unless !user.isEmpty && user.length ≤ 256 do throw ()
    let mut claims := #[]
    for (claim, header) in config.claimHeaders do
      match req.headerAll header with
      | [] => pure ()
      | [value] => claims := claims.push (claim, value)
      | _ => throw ()
    return some (Trusted.verifiedClaims (Trusted.subject (Tokens.digest user)) claims.toList)
  | _ => throw ()

/-- The required gateway actor of `req`: `401` unless the gateway verified one. -/
def gatewayActor (A : Type) [ExternalPrincipal A] (config : GatewayConfig) (req : Req) :
    Contract.CallResult A E :=
  match config.verify req with
  | .ok (some claims) => match ExternalPrincipal.trusted claims with
    | some actor => .ok actor
    | none => .error .unauthenticated
  | _ => .error .unauthenticated

/-- The optional gateway actor of `req`: `none` for an anonymous request; a presented identity
that does not verify is still `401`. -/
def gatewayOptionalActor (A : Type) [ExternalPrincipal A] (config : GatewayConfig) (req : Req) :
    Contract.CallResult (Option A) E :=
  match config.verify req with
  | .ok none => .ok none
  | .ok (some claims) => match ExternalPrincipal.trusted claims with
    | some actor => .ok (some actor)
    | none => .error .unauthenticated
  | .error _ => .error .unauthenticated

/-- The gateway's actor on PostgreSQL: a function of the request, in any snapshot or transaction. -/
def PostgresActor.gateway {s Actor E} [IsSchema s]
    (resolve : {Scope : Type} → Req → Contract.CallResult (Actor Scope) E) : PostgresActor s Actor E :=
  fun _ req _ => pure (resolve req)

/-- Publish a query whose actor the gateway supplies (`resolve`: `gatewayActor` or
`gatewayOptionalActor`) at an explicit route, on SQLite and PostgreSQL. Its response is private. -/
def gatewayQueryAt {s Actor I O E} [IsSchema s]
    (resolve : {Scope : Type} → Req → Contract.CallResult (Actor Scope) E)
    (codecs : Contract.Http.Codecs) (binding : RouteBinding)
    (operation : LeanApi.Core.Operation .query Actor I O E)
    (requirements : operation.Requirements (Native.resources s)) : Published s :=
  (publishQueryCheckedWithResourcesAt codecs operation requirements (fun _ req => Read.pure (resolve req))
    Native.queryAlgebra (fun _ => 422) binding).withPostgres
      (queryPostgresAt codecs binding operation requirements (PostgresActor.gateway resolve))

/-- Publish a command whose actor the gateway supplies, resolved inside its transaction, on
SQLite and PostgreSQL. A command that calls `External.run` runs in three phases with the
implementations in `externals`. -/
def gatewayCommandAt {s Actor I O E} [IsSchema s]
    (resolve : {Scope : Type} → Req → Contract.CallResult (Actor Scope) E)
    (codecs : Contract.Http.Codecs) (binding : RouteBinding)
    (operation : LeanApi.Core.Operation .command Actor I O E)
    (requirements : operation.Requirements (Native.resources s))
    (externals : List ExternalBinding := []) : Published s :=
  let inTransaction : {Scope : Type} → Env → Req → Txn Scope s (Contract.CallError E) (Actor Scope) :=
    fun _ req => match resolve req with
      | .ok actor => pure actor
      | .error error => Txn.throw error
  if !operation.metadata.uses.isEmpty then
    (stagedCommandAt codecs binding operation requirements (fun _ req => Read.pure (resolve req))
      inTransaction externals).withPostgres
        (stagedCommandPostgresAt codecs binding operation requirements (PostgresActor.gateway resolve) externals)
  else
    (publishCommandWithResourcesAt codecs operation requirements inTransaction
      (fun env => Native.commandAlgebra env) (fun _ => 422) binding).withPostgres
        (commandPostgresAt codecs binding operation requirements (PostgresActor.gateway resolve))

end LeanApi.Native
