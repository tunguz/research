import Turns.ReversalStraightBinomialValuation
import Turns.ReversalStraightBinomialRational
import Turns.ReversalStraightBinomialSeries

/-!
# Integrality and decay of the norm at the limiting straight scale

The degree-four test bounds the product of the exponent and the
fourth power of the bond scale. The rational denominator bound
therefore applies to every rescaled norm coefficient, even in a
field with a nondiscrete value group.
-/
namespace Turns.Reversal.Straight
open Filter Topology PowerSeries Poles Circuit

variable {K : Type*} [NormedField K] [CharZero K] [IsUltrametricDist K]
  {Q : ℚ} (x : RepeatScaled Q K) {v : Point K} {y : K}

theorem actual_integral (hr : v 5 ≠ 0) (p : LiftParams v y)
    (h₃ : ‖(3:K)‖ < 1) (hb : RadiusEstimate v y (Q:K)) (hc : Q ≠ 0) :
    IntegralNorm x p.g := by
  let r := -Q/2
  have hr' : r ≠ 0 := div_ne_zero (neg_ne_zero.mpr hc) (by norm_num)
  have h4 : ‖(3:K)‖ ^ (padicValRat 3 r) * ‖(p.g:K)‖^4 ≤ 1 := by
    rw [← rational_val h₃ hr']
    have hz : ‖-(Q:K) * (Pressure.z (2*2) : K) * (p.g:K)^(2*2)‖ ≤ 1 :=
      p.divided_integral hr hb 2 le_rfl
    rw [show Pressure.z (2*2) = 1 from Euler.z_table_le_twelve 4 (by decide),
      Int.cast_one,mul_one,norm_mul,norm_neg,norm_pow] at hz
    rw [show r = -Q/2 from rfl,Rat.cast_div,Rat.cast_neg,Rat.cast_ofNat,
      norm_div,norm_neg,Leading.norm_two h₃,div_one]
    exact hz
  intro n
  rw [actual_binomial]
  by_cases h : coeff n (unitPower r unitTail) = 0
  · simp [← show r = -Q/2 from rfl,h]
  rw [norm_mul,norm_pow,rational_val h₃ h]
  exact scale_bound (norm_pos_iff.mpr (by norm_num)) h₃ (norm_nonneg _)
    p.g.property h4 (power_valuation r n h)

theorem actual_decay (hv : Small v) (hr : v 5 ≠ 0) (p : LiftParams v y)
    (h₃ : ‖(3:K)‖ < 1) (hb : RadiusEstimate v y (Q:K)) (hc : Q ≠ 0) :
    Tendsto (fun n : ℕ => p.χ^n * coeff (2*n) (actualNorm x p.g)) atTop (𝓝 0) := by
  have hc' : ‖p.χ‖ < 1 := by
    rw [p.size,First.base]
    exact max_lt (max_lt (hv 0) (hv 1)) (max_lt (hv 2) (hv 5))
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine tendsto_const_nhds.squeeze
    (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hc') (fun _ => norm_nonneg _) ?_
  intro n
  dsimp only
  rw [norm_mul,norm_pow]
  exact mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) _)
    (actual_integral x hr p h₃ hb hc (2*n))

end Turns.Reversal.Straight
