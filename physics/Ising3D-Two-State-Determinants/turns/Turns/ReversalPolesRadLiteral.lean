import Lean

/-!
# Compressed literals for the five-variable chart

Each input bit pair gives one digit. The elaborator constructs only a
natural number. The proof checking this number against the polynomial
uses ordinary kernel reduction.
-/

namespace Turns.Reversal.Poles.Rad
open Lean Elab Term

private def stretch30 : Nat → Nat → Nat
  | 0, n => n
  | i+1, n =>
    if n < 4 then n
    else
      let k := 1 <<< i
      let hi := n >>> (2*k)
      let lo := n - (hi <<< (2*k))
      (stretch30 i hi <<< (30*k)) ||| stretch30 i lo

elab "lane30 " n:num : term => return mkNatLit (stretch30 12 n.getNat)

end Turns.Reversal.Poles.Rad
