import Ising.Shared.Foundations.Prelude

/-!
# Passing from the uniform field response to the coefficient rate

At field `h = 1 / √n`, the logarithm in Appendix A is `1 + log n / 2`.
The resulting majorant tends to zero independently of the coupling.
-/

namespace Magnetization

open Filter
open scoped Topology

/-- The order-dependent factor in the main uniform estimate. -/
noncomputable def rate (n : ℕ) : ℝ :=
  (n : ℝ) ^ (-(1 : ℝ) / 10) * (1 + Real.log n) ^ ((2 : ℝ) / 5)

/-- The field-dependent factor in the response bound of Appendix A. -/
noncomputable def fieldRate (h : ℝ) : ℝ :=
  h ^ ((1 : ℝ) / 5) * Real.log (Real.exp 1 / h) ^ ((2 : ℝ) / 5)

theorem rate_pos {n : ℕ} (hn : 0 < n) : 0 < rate n := by
  have hlog : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast Nat.succ_le_of_lt hn)
  unfold rate
  positivity

/-- Substituting the field scale into the response bound loses no constant. -/
theorem fieldRate_le_rate {n : ℕ} (hn : 0 < n) :
    fieldRate (1 / Real.sqrt n) ≤ rate n := by
  have hx : 0 < (n : ℝ) := by exact_mod_cast hn
  have hlog : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast Nat.succ_le_of_lt hn)
  have hpow : (1 / Real.sqrt n) ^ ((1 : ℝ) / 5) = (n : ℝ) ^ (-(1 : ℝ) / 10) := by
    rw [one_div (Real.sqrt n), Real.sqrt_eq_rpow, ← Real.rpow_neg_eq_inv_rpow, ← Real.rpow_mul hx.le]
    norm_num
  rw [fieldRate, rate, hpow, one_div (Real.sqrt n), div_inv_eq_mul, Real.log_mul (Real.exp_pos _).ne'
    (Real.sqrt_pos.2 hx).ne', Real.log_exp, Real.log_sqrt hx.le]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)) (by positivity)

/-- Write the rate as `((1 + log n) / n^(1/4))^(2/5)` to apply logarithmic
subpolynomial growth. -/
theorem tendsto_rate : Tendsto rate atTop (𝓝 0) := by
  have hq : (0 : ℝ) < 1 / 4 := by norm_num
  have h := (tendsto_rpow_atTop hq).inv_tendsto_atTop.add
    (isLittleO_log_rpow_atTop hq).tendsto_div_nhds_zero
  rw [zero_add] at h
  refine ((h.rpow_const_nhds_zero (show (0 : ℝ) < 2 / 5 by norm_num)).comp
    tendsto_natCast_atTop_atTop).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hx : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  have hlog : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast Nat.succ_le_of_lt hn)
  change (((n : ℝ) ^ ((1 : ℝ) / 4))⁻¹ + Real.log n / (n : ℝ) ^ ((1 : ℝ) / 4)) ^
    ((2 : ℝ) / 5) = rate n
  rw [← one_div, ← add_div, Real.div_rpow (by positivity) (by positivity),
    ← Real.rpow_mul hx, rate, neg_div, Real.rpow_neg hx, div_eq_mul_inv, mul_comm]
  norm_num

end Magnetization
