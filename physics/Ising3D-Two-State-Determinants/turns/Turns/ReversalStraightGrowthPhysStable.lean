import Turns.ReversalStraightGrowthPhys
import Turns.ReversalStraightFluxProjectStable
import Turns.ReversalStraightFluxTruncateRaw

/-!
# A single inverse and logarithm cutoff for the whole Taylor row

The physical raw window can depend on n. For fixed d take the common
bound 4|d| + 2d₅ + 1 on all normalized windows. For arbitrary n, compare
at a larger raw window where the physical calculation and all four active
channels have settled. The uniform bound brings the normalized coefficients
back to the original cutoff.
-/

noncomputable section
namespace Turns.Reversal.Straight.Infinity.Jet
open Filter PowerSeries Finset
open scoped LaurentPolynomial

variable {K : Type*} [NormedField K] [CharZero K] {f : Exp → K[T;T⁻¹]}

theorem Phys.stable (h : Phys f)
    (hh : ∀ (m n : ℕ) (d : Exp) (N : ℕ), ∀ᶠ L : ℕ in atTop,
      frontCoeff m d n (partialLog N (adjusted K m L * ground K m)) =
        frontCoeff m d n (partialLog N (raw K m L))) : Stable f := by
  refine h.stable_of_comparison fun d => ?_
  filter_upwards [eventually_ge_atTop (4 * (∑ j, d j) + 2 * d 5 + 1)] with N hN
  intro n m
  filter_upwards [frontCoeff_raw m n d (hh m n d),eventually_ge_atTop N] with L hL hL'
  exact hL.symm.trans (frontCoeff_stable m d n N L hN hL').symm

theorem Phys.taylor (h : Phys f)
    (hh : ∀ (m n : ℕ) (d : Exp) (N : ℕ), ∀ᶠ L : ℕ in atTop,
      frontCoeff m d n (partialLog N (adjusted K m L * ground K m)) =
        frontCoeff m d n (partialLog N (raw K m L))) : Taylor f :=
  (h.stable hh).taylor

end Turns.Reversal.Straight.Infinity.Jet
