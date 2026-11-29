import Lean

namespace Contract.Http

/-- One input field carried in the query string. Enum values are URL spellings. -/
structure QueryParameter where
  name : String
  optional : Bool := false
  enumValues? : Option (List String) := none
  deriving Repr, BEq

def QueryParameter.toJson (param : QueryParameter) : Lean.Json :=
  .mkObj ([("name", .str param.name), ("optional", .bool param.optional)] ++
    (param.enumValues?.map fun values => [("enumValues", Lean.toJson values)]).getD [])

private def hexDigit (n : Nat) : Char :=
  if n < 10 then Char.ofNat ('0'.toNat + n) else Char.ofNat ('A'.toNat + n - 10)

/-- Encode a URL component using RFC 3986's unreserved character set. -/
def percentEncode (s : String) : String := Id.run do
  let mut out := ""
  for byte in s.toUTF8.toList do
    let c := Char.ofNat byte.toNat
    if byte.toNat < 128 && (c.isAlphanum || c == '-' || c == '.' || c == '_' || c == '~') then
      out := out.push c
    else
      out := out.push '%' |>.push (hexDigit (byte.toNat / 16)) |>.push (hexDigit (byte.toNat % 16))
  return out

end Contract.Http
