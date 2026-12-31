import Ising.Shared.Foundations.Prelude

/-!
# The image disk in the vertex-deletion argument

For the Möbius update at a neighbour, the distance from the proposed centre
reduces to bounding the norm of `(a + r²) / (1 + a)` by `r`.
-/

namespace Magnetization.Certificate.Outer

private lemma image_numerator {r : ℝ} (hr : 0 < r) (hr' : r < 1)
    {a : ℂ} (ha : ‖a‖ ≤ r) : ‖a + (r : ℂ)^2‖ ≤ r * ‖1 + a‖ := by
  have hsq : ‖a + (r : ℂ)^2‖^2 - (r * ‖1 + a‖)^2 =
      (1 - r^2) * (‖a‖^2 - r^2) := by
    simp only [mul_pow, Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.one_re, Complex.one_im, ← Complex.ofReal_pow, Complex.ofReal_re, Complex.ofReal_im]
    ring
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [← sub_nonpos, hsq]
  exact mul_nonpos_of_nonneg_of_nonpos (by nlinarith) (sub_nonpos.mpr (by gcongr))

/-- The update sends the entire closed disk `‖a‖ ≤ r` to the closed disk
with the centre and radius of the outer-circle lemma in §5. -/
theorem disk_bound {r : ℝ} (hr : 0 < r) (hr' : r < 1) {W a : ℂ} (ha : ‖a‖ ≤ r) :
    ‖(1 + W*a) / (1+a) - (1 - W*(r:ℂ)^2) / (1-(r:ℂ)^2)‖ ≤ ‖1 - W‖ * r / (1-r^2) := by
  have hpos : 0 < 1 - r^2 := by nlinarith
  have hden : ‖1 - (r : ℂ)^2‖ = 1 - r^2 := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]
  have hb : 1 - (r : ℂ)^2 ≠ 0 := norm_pos_iff.mp (hden.symm ▸ hpos)
  have hc : 1 + a ≠ 0 := by
    intro h
    have he : a = (-1 : ℂ) := by linear_combination h
    rw [he, norm_neg, norm_one] at ha
    exact hr'.not_ge ha
  have heq : (1 + W*a) / (1+a) - (1 - W*(r:ℂ)^2) / (1-(r:ℂ)^2) =
      ((W - 1) * (a + (r:ℂ)^2)) / ((1 + a) * (1-(r:ℂ)^2)) := by
    field_simp
    ring
  rw [heq, norm_div, norm_mul, norm_mul, hden, norm_sub_rev W 1, div_mul_eq_div_div,
    mul_div_assoc]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    ((div_le_iff₀ (norm_pos_iff.mpr hc)).mpr (image_numerator hr hr' ha)) (norm_nonneg _)) hpos.le

end Magnetization.Certificate.Outer
