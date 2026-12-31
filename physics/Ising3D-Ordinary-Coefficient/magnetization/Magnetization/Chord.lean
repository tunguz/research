import Ising.Shared.Foundations.Prelude

/-!
# Growth along a chord in the square-root coordinate

For the Taylor estimate we may integrate on the straight segment from the
positive radius `x` to `w`. Along this chord both the modulus and the
absolute imaginary part are bounded by their values at `w`.
-/

namespace Magnetization

theorem chord_norm_sq (z : ℂ) :
    ‖1 - z ^ 2‖ ^ 2 = (1 - ‖z‖ ^ 2) ^ 2 + 4 * z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, pow_two,
    Complex.mul_re, Complex.mul_im]
  ring

/-- The distortion factor `D(z²)` on a chord from `x` to `w` is at most `D(w²)`. -/
theorem chord_ratio_le {x : ℝ} {w z : ℂ} (hx : 0 ≤ x) (hx1 : x < 1) (hw : ‖w‖ = x)
    (hz : z ∈ segment ℝ (x : ℂ) w) :
    ‖z‖ ≤ x ∧ ‖1 - z ^ 2‖ / (1 - ‖z‖ ^ 2) ≤ ‖1 - w ^ 2‖ / (1 - x ^ 2) := by
  obtain ⟨a, b, ha, hb, hab, h⟩ := hz
  have hnorm : ‖z‖ ≤ x := by
    rw [← h]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, hw, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg hx, abs_of_nonneg ha, abs_of_nonneg hb, ← add_mul, hab, one_mul]
  refine ⟨hnorm, ?_⟩
  have him : z.im ^ 2 ≤ w.im ^ 2 := by
    rw [← h, Complex.add_im, Complex.smul_im, Complex.smul_im, Complex.ofReal_im,
      smul_zero, zero_add, smul_eq_mul, mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith [show b ≤ 1 by linarith])
  have hxpos : 0 < 1 - x ^ 2 := by nlinarith
  have hden : 1 - x ^ 2 ≤ 1 - ‖z‖ ^ 2 :=
    sub_le_sub_left (pow_le_pow_left₀ (norm_nonneg _) hnorm 2) 1
  have hzpos := hxpos.trans_le hden
  rw [div_le_div_iff₀ hzpos hxpos]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, mul_pow, chord_norm_sq, chord_norm_sq, hw, add_mul, add_mul,
    mul_comm ((1 - x ^ 2) ^ 2), add_le_add_iff_left]
  exact mul_le_mul (mul_le_mul_of_nonneg_left him (by norm_num))
    (pow_le_pow_left₀ hxpos.le hden 2) (sq_nonneg _) (by positivity)

end Magnetization
