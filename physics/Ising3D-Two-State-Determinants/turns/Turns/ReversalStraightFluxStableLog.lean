import Turns.ReversalStraightGrowthRows
import Turns.ReversalStraightFluxStableBasic

/-! # Stability of the truncated logarithm at a prescribed weight -/
noncomputable section
namespace Turns.Reversal.Straight.Infinity.Jet
open Finset

variable {K : Type*} [CommRing K] [Algebra ℚ K]

theorem logarithm_stable_of (m N L : ℕ) (_hN : 1 ≤ N) (hL : N ≤ L)
    (h : FluxStable m N 1 (1 - adjusted K m N) (1 - adjusted K m L)) :
    High m N (logarithm K m N - logarithm K m L) := by
  let C (j : ℕ) : Ring K := MvPolynomial.C (LaurentPolynomial.C (algebraMap ℚ K (-1 / (j+1:ℚ))))
  have hw := sum_range_add_sum_Ico (fun j => C j * (1 - adjusted K m L)^(j+1)) hL
  rw [logarithm,logarithm,← hw,← sub_sub,← sum_sub_distrib]
  apply High.sub
  · apply High.sum
    intro j _
    rw [← mul_sub]
    exact ((High.c _).mul (h.pow (j+1)).err).mono (by omega)
  · apply High.sum
    intro j hj
    exact ((High.c _).mul (h.right.pow (j+1))).mono (by have := (mem_Ico.mp hj).1; omega)

end Turns.Reversal.Straight.Infinity.Jet
