import Turns.ReversalPolesRadLiteral
import Turns.ReversalPolesRadFast
import Turns.ReversalPolesRadFinite

/-!
# Common evaluation grid for the six radical inclusions

Every digit is a base-2³⁰ lane in a univariate integer evaluation.
The bounds on the first four exponents set the four mixed radices.
The verifier checks the bounds and the carry conditions at every step.
-/

namespace Turns.Reversal.Poles.Rad.Grid
open _root_.Turns.Reversal.Poles.Rad.Kronecker Fast

def box : Exp := (26,30,28,15,27)

def join (xs : List (ℕ × ℕ)) : ℕ :=
  stackVal 30 (xs.foldl (fun s p => push 30 s ⟨p.1,p.2⟩) [])

end Turns.Reversal.Poles.Rad.Grid
