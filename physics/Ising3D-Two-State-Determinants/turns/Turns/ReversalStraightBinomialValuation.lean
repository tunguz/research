import Turns.CircuitBounds
import Mathlib.Analysis.Normed.Field.Ultra

/-! # A fourth-order denominator test for all coefficients

For the pressure unit raised to exponent r, the loss at order n is
at most n/4 times the denominator order of r. At the prime three
this follows from the two-term scale threshold, including the
borderline case of denominator order one.
-/
namespace Turns.Reversal.Straight
open PowerSeries Circuit

private theorem integral_power {r : ℚ} (hr : 0 ≤ padicValRat 3 r) (n : ℕ)
    (hn : coeff n (unitPower r unitTail) ≠ 0) :
    0 ≤ padicValRat 3 (coeff n (unitPower r unitTail)) := by
  obtain ⟨Λ, _, hΛ⟩ := Pressure.exp_integral
  have ht : unitTail = PowerSeries.map (Int.castRingHom ℚ) (Λ - 1) := by
    rw [unitTail,hΛ,map_sub,map_one]
  obtain ⟨s, hs, _⟩ := unitPower_sum r unitTail_constant n
  rw [hs] at hn ⊢
  suffices -1 < (padicValRat 3 (∑ k ∈ s, binom r k * coeff n (unitTail ^ k)) : ℚ) by
    have h : (-1:ℤ) < padicValRat 3 (∑ k ∈ s, binom r k * coeff n (unitTail ^ k)) :=
      by exact_mod_cast this
    omega
  refine valuation_sum_gt (fun k _ h => ?_) hn
  rw [padicValRat.mul (left_ne_zero_of_mul h) (right_ne_zero_of_mul h)]
  refine lt_of_lt_of_le (by norm_num : (-1:ℚ) < 0)
    (Int.cast_nonneg (add_nonneg (binom_integral hr k) ?_))
  rw [ht,← map_pow,coeff_map,Int.coe_castRingHom,padicValRat.of_int]
  exact Int.natCast_nonneg _

theorem power_valuation (r : ℚ) (n : ℕ)
    (hn : coeff n (unitPower r unitTail) ≠ 0) :
    0 ≤ 4 * padicValRat 3 (coeff n (unitPower r unitTail)) + n * max 0 (-padicValRat 3 r) := by
  by_cases hr : 0 ≤ padicValRat 3 r
  · rw [max_eq_left (neg_nonpos.mpr hr),mul_zero,add_zero]
    exact mul_nonneg (by decide) (integral_power hr n hn)
  let m := (-padicValRat 3 r).toNat
  have hm : 0 < m := by unfold m; omega
  have hv : padicValRat 3 r = -(m : ℤ) := by unfold m; omega
  have hm' : 1 ≤ (m : ℚ) := by exact_mod_cast hm
  have hw : threshold 3 m ≤ (m:ℚ)/4 := by
    rw [threshold,ite_eq_left rfl]
    exact max_le (by linarith) (by linarith)
  obtain ⟨d,_,hd⟩ := unitTail_initial (p := 3) hm
  have h := unitPower_reduces hm hv unitTail_constant hd hw
  rw [max_eq_right (by omega),hv,neg_neg]
  by_cases h0 : n = 0
  · subst n
    rw [coeff_zero_eq_constantCoeff_apply,h.1]
    simp
  have hp := h.2 n (by omega) hn
  have hp' : 0 ≤ (4:ℚ) * padicValRat 3 (coeff n (unitPower r unitTail)) + n * (m:ℚ) := by
    linarith only [hp]
  exact_mod_cast hp'

theorem scale_bound {t x : ℝ} {u v : ℤ} {n : ℕ} (ht : 0 < t) (ht' : t < 1)
    (hx : 0 ≤ x) (hx' : x ≤ 1) (h : t^v * x^4 ≤ 1)
    (hu : 0 ≤ 4*u + n * max 0 (-v)) : x^n * t^u ≤ 1 := by
  have hb : x^4 ≤ t ^ max 0 (-v) := by
    rcases le_total (-v) 0 with hv|hv
    · rw [max_eq_left hv,zpow_zero]
      exact pow_le_one₀ hx hx'
    · rw [max_eq_right hv,zpow_neg,inv_eq_one_div,le_div_iff₀ (zpow_pos ht v),mul_comm]
      exact h
  apply (pow_le_one_iff_of_nonneg (mul_nonneg (pow_nonneg hx n) (zpow_pos ht u).le)
    (by decide : 4 ≠ 0)).mp
  rw [mul_pow,← pow_mul,mul_comm n,pow_mul]
  apply le_trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (pow_nonneg hx _) hb n) (pow_nonneg (zpow_pos ht _).le 4))
  have hz : t ^ (4*u + n * max 0 (-v)) ≤ 1 := by
    rw [← Int.toNat_of_nonneg hu,zpow_natCast]
    exact pow_le_one₀ ht.le ht'.le
  rw [zpow_add₀ ht.ne',zpow_mul',zpow_mul',zpow_natCast,mul_comm] at hz
  exact hz

end Turns.Reversal.Straight
