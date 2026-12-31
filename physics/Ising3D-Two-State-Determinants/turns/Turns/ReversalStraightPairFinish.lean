import Turns.ReversalStraightConvOrigin
import Turns.ReversalStraightPairDet
import Turns.ReversalStraightPairTest

/-! # Single-active term in the quadratic derivative -/
noncomputable section
namespace Turns.Reversal.Straight.First.Face
open PowerSeries ProjectionMoments

theorem pure_q_simple (K : Type*) [NormedField K] [CharZero K] (a b : ℕ) (hab : a+b = 2) :
    Pole.Poly (Taylor.pick (Finsupp.equivFunOnFinite.symm q2Index)
      (C (Taylor.select (a,0,b) * MvPolynomial.C ((6:K)⁻¹)) * Taylor.face K (a,0,b) 1) *
        (1-X)) := by
  rw [pick_q]
  refine pick_clear _ _ ?_
  dsimp only
  rw [slice_zero,hab]
  apply Pair.slice_simple
  apply Pair.slice_simple
  rw [Pair.project_eq]
  exact Pair.log_simple _ _

theorem q_square_simple (K : Type*) [NormedField K] [CharZero K] (a b : ℕ) (_ha : 0<a)
    (hab : a+b=2) :
    Pole.Poly (Taylor.pick (Finsupp.equivFunOnFinite.symm q2Index)
      (C (Taylor.select (a,0,b) * MvPolynomial.C ((6:K)⁻¹)) * Taylor.face K (a,0,b) 1) *
        (1-X)) := pure_q_simple K a b hab

end Turns.Reversal.Straight.First.Face
