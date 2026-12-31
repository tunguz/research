import Turns.ReversalStraightConvParts
import Turns.ReversalStraightConvShift

/-!
# Thermal displacement of a first-order row

A residual power ρᵇ contributes an additional Yᵇ to the numerator.
This compensates for the b omitted positions in its thermal index.
The original row is precisely the tail of the reconstructed numerator.
-/
noncomputable section
namespace Turns.Reversal.Straight.First.Face.Linear
open PowerSeries ProjectionMoments ProjectionMoments.Pole Finset

variable {R : Type*} [CommRing R] [Algebra ℚ R]

def liftRow (p E q : R) (r : ℕ) : R⟦X⟧ :=
  ∑ nu ∈ antidiagonal r, output 1 nu.2 (shift (eta 1 (prodLog p E q)) nu.1)

theorem row_tail (p E q : R) (r k : ℕ) :
    coeff k (Turns.Projection.Mixed.row 1 0 p E q 1 (1,0,r)) =
      coeff (k+r) (liftRow p E q r) := by
  rw [row_parts, liftRow, map_sum]
  refine sum_congr rfl fun nu hn => ?_
  rw [output, coeff_mk, shift, map_sum, map_sum]
  refine sum_congr rfl fun ab hab => ?_
  rw [HasAntidiagonal.mem_antidiagonal] at hn hab
  have hu : ab.2 ≤ k+r := by omega
  have he : k+r-ab.2 = k+(nu.2+ab.1) := by omega
  rw [part_test, coeff_X_pow_mul', ite_eq_left hu, he, hab]

end Turns.Reversal.Straight.First.Face.Linear
