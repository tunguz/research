import Lean.Elab.Term

/-! An input notation for long integer literals. Parsing produces only
an integer expression. The packet contents remain entirely untrusted. -/
open Lean
elab "evPacket% " fields:str : term => do
  let mut z : Int := 0
  for field in fields.getString.splitOn "," do
    let some a := field.toInt? | throwError "invalid integer coefficient"
    z := z * (2^1536 : Nat) + a
  pure (mkIntLit z)
