import Turns.ReversalStraightTaylorPanel
import Turns.ReversalStraightTaylorFlatten
import Turns.ReversalStraightTaylorEmbed
import Turns.ReversalStraightFluxProject

noncomputable section
namespace Turns.Reversal.Straight.Infinity.Jet
open PowerSeries Finset
open scoped LaurentPolynomial

variable {K : Type*} [CommRing K]

private def front (m : ℕ) (d : Exp) (n : ℕ) : Ring K →+ K where
  toFun := frontCoeff m d n
  map_add' := frontCoeff_add _ _ _
  map_zero' := by
    simpa only [sub_self] using frontCoeff_sub m d n (0:Ring K) 0

theorem front_panel_sum (m : ℕ) (d : Exp) (n N : ℕ) (f : Ring K)
    (h : ∀ u ∈ f.coeff.support,
      frontCoeff m d n (inactiveSub K m N (MvPolynomial.monomial u (f.coeff u))) =
        panel m d n (embedJet K (MvPolynomial.monomial u (f.coeff u)))) :
    frontCoeff m d n (inactiveSub K m N f) =
      panel m d n (embedJet K f) := by
  change front m d n (inactiveSub K m N f) = _
  rw [MvPolynomial.as_sum f,map_sum,map_sum,map_sum,map_sum]
  exact sum_congr rfl h

end Turns.Reversal.Straight.Infinity.Jet
