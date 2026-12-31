import Turns.ReversalStraightGrowthStable
import Turns.ReversalStraightFluxTruncateDef
import Turns.ReversalStraightFluxRaw
import Turns.ReversalStraightFluxProject

/-!
# Physical Taylor coefficients and the window comparison

The physical input below allows independent cutoffs at each coefficient.
The desired output has one cutoff for *all* Taylor orders, at fixed
parameter exponent. Finiteness of the active sectors and the uniform
cost cutoff in the normalized logarithm separate these quantifiers.
-/
noncomputable section
namespace Turns.Reversal.Straight.Infinity.Jet
open Filter PowerSeries Finset
open scoped LaurentPolynomial

variable {K : Type*} [NormedField K] [CharZero K] {f : Exp → K[T;T⁻¹]}

def Phys (f : Exp → K[T;T⁻¹]) : Prop :=
  ∀ d n, ∀ᶠ L in atTop, coeff n (Decay.expand (f d)) =
    (n:K)/6 * ∑ m ∈ range 4, ((Nat.choose 3 m * 2^m : ℕ):K) *
      frontCoeff m d n (partialLog L (raw K m L))

set_option maxHeartbeats 500000 in
theorem Phys.stable_of_comparison (h : Phys f)
    (hc : ∀ d, ∀ᶠ N : ℕ in atTop, ∀ n m, ∀ᶠ L : ℕ in atTop,
      frontCoeff m d n (partialLog L (raw K m L)) =
        frontCoeff m d n (logarithm K m N)) : Stable f := by
  intro d
  filter_upwards [hc d] with N hN
  intro n
  have hm : ∀ᶠ L : ℕ in atTop, ∀ m ∈ range 4,
      frontCoeff m d n (partialLog L (raw K m L)) =
        frontCoeff m d n (logarithm K m N) := by
    rw [eventually_all_finset]
    exact fun m _ => hN n m
  obtain ⟨L,hL,hL'⟩ := ((h d n).and hm).exists
  refine hL.trans (congrArg ((n:K)/6 * ·) ?_)
  refine Eq.trans ?_ (coeff_numerator d N n).symm
  exact sum_congr rfl fun m h =>
    congrArg (((Nat.choose 3 m * 2^m : ℕ):K) * ·) (hL' m h)

end Turns.Reversal.Straight.Infinity.Jet
