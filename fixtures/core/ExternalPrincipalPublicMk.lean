import LeanApi.Core
open LeanApi.Core
-- A gateway actor anyone could construct would be forgeable.
structure Guest where
  subject : Subject
  deriving ExternalPrincipal
