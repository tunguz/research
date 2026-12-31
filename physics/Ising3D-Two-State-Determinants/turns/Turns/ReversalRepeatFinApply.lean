import Turns.ReversalRepeatFinChecks
import Turns.ReversalRepeatFinLink
import Turns.ReversalWalkCube

/-!
# The five secondary ideal memberships imply the residue constraints

The characteristic-three roots in this reduction belong to the actual
walk polynomials, including the integral divided row at order 18. The
remaining input of this intermediate theorem identifies the three
sparse arrays of generators with those walk polynomials.
-/
namespace Turns.Reversal.Poles

variable {K : Type*} [NormedField K] [CharZero K] [IsUltrametricDist K]

open Secondary in
theorem repeated_finite_of_rows
    (ht : ∀ q : ℤ, (q = 0 ∨ q = 1 ∨ q = -1) →
      (Secondary.rows q).map Finite.polynomial = (Secondary.orders q).map (Secondary.generator rootedRows q))
    (h₃ : ‖(3 : K)‖ < 1) : RepeatFinite K :=
  (Secondary.checked ht).repeatFinite decoded h₃

end Turns.Reversal.Poles
