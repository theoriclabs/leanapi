import LeanApi.Core.Op
import LeanApi.Http.Features
import LeanCrypto

namespace LeanApi.Http

open Lean LeanApi.Core Contract

/-- Monotonic committed revisions, scoped to one database timeline. Use a new namespace
after a restore/reset to prevent older validators from matching. Return `none` until a
complete set of current revisions is available. -/
structure RevisionSource where
  cacheNamespace : String
  read : List String → IO (Option (List (String × Nat)))

private def cacheControl : CachePolicy → String
  | .privateNoStore => "private, no-store"
  | .publicRevalidate maxAge stale =>
    s!"public, max-age={maxAge}, stale-while-revalidate={stale}"
  | .publicETag maxAge => s!"public, max-age={maxAge}"

private def RevisionSource.tag (source : RevisionSource) (identity : OperationId)
    (input : Json) (entities : List String) : IO (Option String) := do
  let entities := entities.eraseDups.mergeSort
  let some revisions ← (try source.read entities catch _ => pure none) | return none
  let revisions := revisions.mergeSort (fun a b => a.1 ≤ b.1)
  unless revisions.map Prod.fst == entities do return none
  let key := Json.arr #[.str source.cacheNamespace, .str identity.namespaceName, .str identity.name,
    .str identity.version, input, toJson revisions]
  return some s!"W/\"{LeanCrypto.Hex.encode (LeanCrypto.sha256 key.compress.toUTF8)}\""

private def matchesTag (req : Req) (tag : String) : Bool :=
  -- Only the entire field can be a wildcard. At this stage the projection's existence
  -- is unknown, so only an explicit validator may skip the projection.
  (req.headerAll "if-none-match").any fun header =>
    (parseETags header).contains ((tag.drop 2).toString)

private def canCache (response : Res) : Bool :=
  response.status == 200 && response.stream.isNone && (response.header? "set-cookie").isNone

/-- Run a decoded, request-independent public GET. On a cache miss sample revisions
again after projection so a concurrent commit cannot label old data with a new tag.
Missing or changing revisions fall back to the private response. -/
def cacheQuery (policy : CachePolicy) (source : Option RevisionSource) (identity : OperationId)
    (input : Json) (entities : List String) (req : Req) (project : IO (Except ε Res)) :
    IO (Except ε Res) := do
  match policy with
  | .privateNoStore => project
  | .publicRevalidate _ _ => do
    let result ← project
    return result.map fun response =>
      if canCache response then response.setHeader "cache-control" (cacheControl policy) else response
  | .publicETag _ =>
    let some source := source | return ← project
    let some tag ← source.tag identity input entities | return ← project
    let decorate (response : Res) :=
      (response.setHeader "etag" tag).setHeader "cache-control" (cacheControl policy)
    if matchesTag req tag then return .ok (decorate (Res.empty 304))
    match ← project with
    | .error fault => return .error fault
    | .ok response =>
      unless canCache response do return .ok response
      if (← source.tag identity input entities) != some tag then return .ok response
      let wildcard := (req.headerAll "if-none-match").map (·.trimAscii.toString) == ["*"]
      return .ok (decorate (if wildcard then Res.empty 304 else response))

end LeanApi.Http
