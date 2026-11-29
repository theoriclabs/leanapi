import LeanApi.Http.Router

namespace LeanApi.Http

/-- Committed invalidation metadata. The HTTP boundary has no row or scope payload. -/
structure EntityRevision where
  entity : String
  revision : Nat
  deriving Repr, BEq

structure InvalidationSubscription where
  /-- Wait for one event or EOF. `close` must wake this call. -/
  recv : IO (Option EntityRevision)
  close : IO Unit

/-- One server-owned source. Each HTTP stream asks for one subscription across its
entire authorized entity set; the host owns the lifetime of the shared listener.
Pass the request so the feed can constrain revisions to the authenticated scope. -/
structure InvalidationFeed where
  subscribe : Req → List String → IO InvalidationSubscription

structure InvalidationEvents where
  feed : InvalidationFeed
  /-- Exact wire names. An entity absent from both allowlists is never exposed. -/
  publicEntities : List String := []
  /-- Resolve a verified request principal to the additional entities whose revisions it
  may observe. Use a scope-filtered feed when a principal may observe only some changes
  within an entity. -/
  authenticatedEntities : Req → IO (Except Problem (List String)) :=
    fun _ => pure (.error (Problem.make 401))

private def names (req : Req) : Option (List String) := do
  let [raw] := req.queryAll "entities" | none
  let values := raw.splitOn ","
  guard (!values.any String.isEmpty && values.length == values.eraseDups.length)
  return values

private def failure (problem : Problem) : Res :=
  problem.toRes.setHeader "cache-control" "private, no-store"

/-- Mount with the application's credential middleware or a principal resolver. -/
def InvalidationEvents.route (events : InvalidationEvents) : Route :=
  Route.get "/_lean/events" fun req => do
    let some entities := names req
      | return failure (Problem.badRequest "expected one list of distinct entity names")
    let restricted := entities.filter (!events.publicEntities.contains ·)
    unless restricted.isEmpty do
      match ← events.authenticatedEntities req with
      | .error error => return failure error
      | .ok allowed =>
        unless restricted.all (allowed.contains ·) do return failure Problem.forbidden
    return Res.sse fun writer => do
      let subscription ← events.feed.subscribe req entities
      writer.withCleanup (do
        unless ← writer.send (.comment "connected") do return
        while !(← writer.isClosed) do
          let some event ← subscription.recv | break
          if entities.contains event.entity then
            unless ← writer.send (.json "invalidate" (Lean.Json.mkObj
              [("entity", .str event.entity), ("revision", Lean.toJson event.revision)])) do break)
        subscription.close

end LeanApi.Http
