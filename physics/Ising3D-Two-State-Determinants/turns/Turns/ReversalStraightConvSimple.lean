import Turns.ReversalStraightConvGlue
import Turns.ReversalStraightConvPhaseBound
import Turns.ReversalStraightConvAxis
import Turns.ReversalStraightConvPick

/-!
# Uniform first-variation simple pole

Only the first variation in the active variables is taken. All radial
coefficients and all implicit moment orders are included. Multiplying
by the determinant at zero amplitude clears the entire variation.
The shifted diagonal transports its three factors to the safe recurrence.
-/
noncomputable section
namespace Turns.Reversal.Straight.First.Face
open PowerSeries ProjectionMoments ProjectionMoments.Pole Finset

namespace Linear
variable {R : Type*} [CommRing R] [Algebra ℚ R]

theorem simple_row (p E q : R) (r : ℕ) :
    Pole.Poly (Turns.Projection.Mixed.row 1 0 p E q 1 (1,0,r) * (1-X)) := by
  refine poly_tail r _ _ (row_tail p E q r) ?_
  rw [liftRow, sum_mul]
  refine Pole.Poly.sum _ _ (fun nu _ => ?_)
  apply safe_steps (shift_bound p E q)
  intro n
  have h := shift_poly _ (cleared_prod p E q) n
  rw [shift_axis, shift_axis, shift_axis] at h
  exact h

end Linear

theorem linear_simple (K : Type*) [NormedField K] [CharZero K] (d : Exp) (h : d 3 = 0)
    (r : ℕ) :
    Pole.Poly (Taylor.pick (Finsupp.equivFunOnFinite.symm d)
      (C (Taylor.select (1,r,0) * MvPolynomial.C ((6:K)⁻¹)) * Taylor.face K (1,r,0) 1) * (1-X)) :=
  linear_simple_of K d h r (fun p E q => Linear.simple_row p E q r)

end Turns.Reversal.Straight.First.Face
