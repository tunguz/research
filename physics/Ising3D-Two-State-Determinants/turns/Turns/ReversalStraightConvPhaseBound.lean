import Turns.ReversalStraightConvPhase
import Turns.ReversalStraightConvEta
import Turns.ReversalStraightConvShift

/-!
# Bound after selection and shifting

The diagonal in the two radial powers is a finite sum at each degree.
Taking it and multiplying by powers of Y preserve the uniform bound on
negative phase degree for the first variation.
-/
noncomputable section
namespace Turns.Reversal.Straight.First.Face.Linear
open PowerSeries ProjectionMoments ProjectionMoments.Pole

variable {R : Type*} [CommRing R] [Algebra ℚ R]

theorem shift_bound (p E q : R) (n : ℕ) : Bound 1 (shift (eta 1 (prodLog p E q)) n) := by
  intro y
  rw [shift, map_sum]
  refine bounded_sum fun ab _ => ?_
  rw [coeff_X_pow_mul']
  split
  · intro e he
    by_contra! h
    apply Finsupp.mem_support_iff.mp he
    ext1 s
    rw [select_coeff, eta_coeff, bound_phase _ _ _ _ _ _ _ _ _ h, map_zero]
  · exact bounded_zero

end Turns.Reversal.Straight.First.Face.Linear
