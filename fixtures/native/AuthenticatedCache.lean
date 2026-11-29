import LeanApi.Core

open LeanApi.Core LeanDb.Model

structure Member where
  name : String
  deriving Entity

structure SignedIn where
  id : Ref Member

instance : Principal SignedIn where
  Profile := Member
  id := SignedIn.id
  trusted := fun id _ => ⟨id⟩

def privateRead (_view : SignedIn) : ReadOp Empty Nat := pure 7
derive_operation privateRead

instance : QueryCache privateRead.operation where
  policy := .publicETag
