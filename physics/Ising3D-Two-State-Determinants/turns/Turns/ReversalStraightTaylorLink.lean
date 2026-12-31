import Turns.ReversalStraightTaylorIndex
import Turns.ReversalStraightTaylorChannel
import Turns.ReversalStraightTaylorMonomial

/-!
# The phase polynomial of a single thermal diagonal

A monomial in a contributes exactly one explicit degree, whereas
each signed moment contributes its own nonnegative implicit degree.
These must be counted together to recover the radial scaling.
-/
noncomputable section
namespace Turns.Reversal.Straight.Infinity.Jet
open PowerSeries ProjectionMoments ProjectionMoments.Pole Finset
open scoped LaurentPolynomial

variable {K : Type*} [CommRing K]

theorem panel_monomial (m : ℕ) (d : Exp) (n : ℕ) (u : Index) (a : K[T;T⁻¹])
    (h₆ : u 6 ≤ u 5) :
    panel m d n (embedJet K (MvPolynomial.monomial u a)) = canon m d n u a := by
  rw [panel_apply,← canon_single m d n u a h₆]
  refine sum_congr rfl fun i _ => ?_
  rw [embed_monomial]
  by_cases h : i.1.1 = amount u
  · rw [ite_eq_left h,test_param]
    simp only [h,true_and]
  · simp [h]

end Turns.Reversal.Straight.Infinity.Jet
