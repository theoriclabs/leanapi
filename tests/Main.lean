import LeanApiTests.Http
import LeanApiTests.Middleware
import LeanApiTests.Notes
import LeanApiTests.Auth
import LeanApiTests.Games
import LeanApiTests.Differential
import LeanApiTests.Tier2
import LeanApiTests.Props
import LeanApiTests.PropsCommands
import LeanApiTests.PropsKernel
import LeanApiTests.Registry
import LeanApiTests.Endpoint
import LeanApiTests.TransactionClock
import LeanApiTests.DbEndpoint
import LeanApiTests.Idempotency
import LeanApiTests.Helpdesk
import LeanApiTests.Billing
import LeanApiTests.Scheduling
import LeanApiTests.BlockingPool
import LeanApiTests.JwtSecurity
import LeanApiTests.SseStream

open LeanApi.Test

def main : IO UInt32 := do
  let ((), r) ← (do
    Tests.Http.run
    Tests.Middleware.run
    Tests.Notes.run
    Tests.Auth.run
    Tests.Games.run
    Tests.Differential.run
    Tests.Tier2.run
    Tests.Props.run
    Tests.Endpoint.run
    Tests.TransactionClock.run
    Tests.DbEndpoint.run
    Tests.Idempotency.run
    Tests.HelpdeskHttp.run
    Tests.Billing.run
    Tests.Schedule.run
    Tests.BlockingPool.run
    Tests.JwtSecurity.run
    Tests.SseStream.run
    : TestM Unit).run {}
  IO.println s!"\n{r.passed} passed, {r.failed.length} failed"
  (← IO.getStdout).flush
  -- Exit now: a deadlocked blocking job (a regression) would otherwise hold
  -- the process open, since the runtime waits for dedicated threads.
  IO.Process.exit (if r.failed.isEmpty then 0 else 1)
