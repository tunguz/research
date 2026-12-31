import Turns.ReversalStraightFluxProject
import Turns.ReversalStraightFluxStable

/-! # Stable Taylor coefficients of all four finite-window logarithms -/
noncomputable section
namespace Turns.Reversal.Straight.Infinity.Jet
open PowerSeries Finset

variable {K : Type*} [CommRing K] [Algebra ℚ K]

theorem frontCoeff_stable (m : ℕ) (d : Exp) (n N L : ℕ)
    (hN : 4 * (∑ j, d j) + 2 * d 5 + 1 ≤ N) (hL : N ≤ L) :
    frontCoeff m d n (logarithm K m N) = frontCoeff m d n (logarithm K m L) := by
  rw [← sub_eq_zero, ← frontCoeff_sub]
  apply frontCoeff_high
  exact (logarithm_stable m N L (by omega) hL).mono (by omega)

end Turns.Reversal.Straight.Infinity.Jet
