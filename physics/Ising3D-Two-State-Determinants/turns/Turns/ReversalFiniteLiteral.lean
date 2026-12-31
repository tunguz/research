import Lean

/-!
Each hexadecimal digit encodes two ternary entries. The elaborator produces
only natural literals. All checks on these literals are ordinary theorems.
-/
namespace Turns.Reversal.Literal
open Lean Elab Term

private def stretch : Nat → Nat → Nat
  | 0, n => n
  | i+1, n =>
    let k := 1 <<< i
    if n < 4 then n
    else
      let upper := n >>> (2*k)
      let lower := n - (upper <<< (2*k))
      (stretch i upper <<< (32*k)) ||| stretch i lower

elab "inflate " n:num : term => return mkNatLit (stretch 15 n.getNat)
end Turns.Reversal.Literal
