import Ising.Shared.Foundations.Prelude

/-!
# Angular decay on the coefficient circle

At radius `r` the inverse Cauchy kernel has modulus `diskRatio r θ ^ (-n)`.
The lower bound for its logarithmic decay holds down to radius zero.
-/

namespace Magnetization

/-- The value of the manuscript's `D(Y)` at `Y = r exp(iθ)` for `r ≥ 0`. -/
noncomputable def diskRatio (r θ : ℝ) : ℝ :=
  ‖(1 : ℂ) - r * Complex.exp (θ * Complex.I)‖ / (1 - r)

theorem continuous_diskRatio (r : ℝ) : Continuous (diskRatio r) := by
  unfold diskRatio
  simp_rw [div_eq_mul_inv]
  fun_prop

private theorem norm_circle_point {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) :
    ‖(r : ℂ) * Complex.exp (θ * Complex.I)‖ = r := by
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg hr]

theorem one_le_diskRatio {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) (θ : ℝ) :
    1 ≤ diskRatio r θ := by
  apply (one_le_div (sub_pos.mpr hr')).2
  simpa only [norm_one, norm_circle_point hr] using
    norm_sub_norm_le (1 : ℂ) ((r : ℂ) * Complex.exp (θ * Complex.I))

private theorem sq_circle_distance {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) :
    ‖(1 : ℂ) - r * Complex.exp (θ * Complex.I)‖ ^ 2 =
      1 + r ^ 2 - 2 * r * Real.cos θ := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.normSq_eq_norm_sq,
      Complex.normSq_eq_norm_sq, norm_one, norm_circle_point hr, one_mul,
      Complex.conj_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re]
  ring

/-- Gaussian decay in the Cauchy inversion integral of §4. The estimate uses
`1 - 1 / D² ≤ 2 log D` and Jordan's inequality. -/
theorem log_diskRatio_lower {r θ : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 3 / 4)
    (hθ : |θ| ≤ Real.pi) : (1 / 100 : ℝ) * r * θ ^ 2 ≤ Real.log (diskRatio r θ) := by
  have hr1 : r < 1 := by linarith
  have hD : 0 < diskRatio r θ := zero_lt_one.trans_le (one_le_diskRatio hr hr1 θ)
  have hlog := Real.one_sub_inv_le_log_of_pos (pow_pos hD 2)
  rw [Real.log_pow, Nat.cast_ofNat] at hlog
  let N := ‖(1 : ℂ) - r * Complex.exp (θ * Complex.I)‖
  have hn : 0 < N := (div_pos_iff_of_pos_right (sub_pos.mpr hr1)).mp hD
  have hN : N ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one, norm_circle_point hr]
    linarith
  have hcoef : (1 / 8 : ℝ) ≤ 2 / Real.pi ^ 2 := by
    apply (le_div_iff₀ (by positivity)).mpr
    nlinarith [Real.pi_lt_four, Real.pi_pos]
  have hcos : Real.cos θ ≤ 1 - 1 / 8 * θ ^ 2 :=
    (Real.cos_le_one_sub_mul_cos_sq hθ).trans
      (sub_le_sub_left (mul_le_mul_of_nonneg_right hcoef (sq_nonneg θ)) 1)
  have hlower : 1 / 4 * r * θ ^ 2 ≤ N ^ 2 - (1 - r) ^ 2 := by
    rw [show N ^ 2 = _ from sq_circle_distance hr θ]
    linarith only [mul_le_mul_of_nonneg_left hcos hr]
  have hupper : 2 * (1 / 100 * r * θ ^ 2) * N ^ 2 ≤ 1 / 4 * r * θ ^ 2 := by
    have hNs : N ^ 2 ≤ 4 := by nlinarith
    nlinarith only [mul_le_mul_of_nonneg_left hNs (show 0 ≤ r * θ ^ 2 by positivity),
      show 0 ≤ r * θ ^ 2 by positivity]
  have h : 2 * (1 / 100 * r * θ ^ 2) ≤ 1 - (diskRatio r θ ^ 2)⁻¹ := by
    change _ ≤ 1 - ((N / (1 - r)) ^ 2)⁻¹
    rw [div_pow, inv_div, le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ (by positivity)]
    linarith only [hupper, hlower]
  linarith only [h, hlog]

end Magnetization
