import Magnetization.Certificate

/-!
# Laurent and logarithmic terms of the harmonic majorant

For the logarithmic term the Möbius map sends the exterior of the
inner circle into the open right half-plane. Its principal logarithm
therefore gives the required single-valued holomorphic function.
-/

noncomputable section

namespace Magnetization.Certificate

open Real

private def ratio (w : ℂ) : ℂ :=
  (w - (√Inner.R : ℂ)) / (w + (√Inner.R : ℂ))

private lemma ratio_ne {w : ℂ} (ha : 0 < w.im) : w + (√Inner.R : ℂ) ≠ 0 := by
  intro h
  have hm := congrArg Complex.im h
  simp at hm
  exact ha.ne' hm

private lemma ratio_re (w : ℂ) : (ratio w).re =
    (‖w‖^2 - Inner.R) / Complex.normSq (w + (√Inner.R : ℂ)) := by
  rw [ratio, Complex.div_re, ← add_div, Complex.sub_re, Complex.add_re,
    Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.ofReal_re,
    ← Complex.normSq_eq_norm_sq, Complex.normSq_apply w]
  congr 1
  nlinarith [sq_sqrt (show 0 ≤ Inner.R by norm_num [Inner.R])]

private lemma ratio_re_pos {w : ℂ} (hr : Inner.R < ‖w‖^2) (ha : 0 < w.im) :
    0 < (ratio w).re := by
  rw [ratio_re]
  exact div_pos (sub_pos.mpr hr) (Complex.normSq_pos.mpr (ratio_ne ha))

private lemma ratio_im (w : ℂ) : (ratio w).im =
    (2 * √Inner.R * w.im) / Complex.normSq (w + (√Inner.R : ℂ)) := by
  rw [ratio, Complex.div_im, ← sub_div, Complex.sub_re, Complex.add_re,
    Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.ofReal_re]
  ring

private lemma ratio_arg {w : ℂ} (hr : Inner.R < ‖w‖^2) (ha : 0 < w.im) :
    (ratio w).arg = arctan (2 * √Inner.R * w.im / (‖w‖^2 - Inner.R)) := by
  have h := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (.inl (ratio_re_pos hr ha)))
  rw [← arctan_tan h.1 h.2, Complex.tan_arg, ratio_im, ratio_re,
    div_div_div_cancel_right₀ (Complex.normSq_pos.mpr (ratio_ne ha)).ne']

private def laurent (k : ℕ) (w : ℂ) : ℂ :=
  (↑(((17/100 : ℝ)^k) / (1-(17/100 : ℝ)^k)) : ℂ) * (-(w^k)⁻¹ - w^k)

private lemma laurent_im {w : ℂ} (hw : w ≠ 0) (k : ℕ) (hk : k ≠ 0) :
    (laurent k w).im = g k (‖w‖^2) * (w^k).im := by
  have hn := norm_pos_iff.mpr hw
  have hden : 0 < 1 - (17/100 : ℝ)^k :=
    sub_pos.mpr (pow_lt_one₀ (by norm_num) (by norm_num) hk)
  rw [laurent, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
    Complex.sub_im, Complex.neg_im, Complex.inv_im, map_pow, Complex.normSq_eq_norm_sq, g]
  field_simp

private lemma cube_im (w : ℂ) : (w^3).im = w.im * (3*‖w‖^2 - 4*w.im^2) := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, pow_succ, sq]
  simp only [Complex.mul_im, Complex.mul_re]
  ring

/-- Holomorphic correction to the arcsine part of the majorant. -/
def holRest (w : ℂ) : ℂ :=
  Complex.I * ((↑(11/100 : ℝ) : ℂ) * w +
    (↑(15/4 : ℝ) : ℂ) * laurent 1 w + (↑(67/80 : ℝ) : ℂ) * laurent 3 w -
    (↑(2 * Inner.F / π) : ℂ) * Complex.log (ratio w))

private lemma nonzero_of_im {w : ℂ} (ha : 0 < w.im) : w ≠ 0 := by
  rintro rfl
  exact (lt_irrefl (0 : ℝ)) ha

theorem holRest_re {w : ℂ} (hr : Inner.R < ‖w‖^2) (ha : 0 < w.im) :
    (holRest w).re =
      -w.im * (11/100 + (15/4)*g 1 (‖w‖^2) + (67/80)*g 3 (‖w‖^2)*(3*‖w‖^2-4*w.im^2)) +
      2 * Inner.F / π * arctan (2 * √Inner.R * w.im / (‖w‖^2 - Inner.R)) := by
  have hw := nonzero_of_im ha
  rw [holRest, Complex.I_mul_re]
  simp only [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.log_im, zero_mul, add_zero]
  rw [laurent_im hw 1 one_ne_zero, laurent_im hw 3 (by decide), ratio_arg hr ha,
    pow_one, cube_im]
  ring

private lemma laurent_diff {w : ℂ} (hw : w ≠ 0) (k : ℕ) :
    DifferentiableAt ℂ (laurent k) w := by
  unfold laurent
  have hp := pow_ne_zero k hw
  fun_prop

theorem holRest_diff {w : ℂ} (hr : Inner.R < ‖w‖^2) (ha : 0 < w.im) :
    DifferentiableAt ℂ holRest w := by
  have hw := nonzero_of_im ha
  have hratio : DifferentiableAt ℂ ratio w := by
    unfold ratio
    have h : DifferentiableAt ℂ (fun z : ℂ ↦ z) w := differentiableAt_id
    exact (h.sub_const _).div (h.add_const _) (ratio_ne ha)
  have hlog := hratio.clog (Complex.mem_slitPlane_iff.mpr (.inl (ratio_re_pos hr ha)))
  have h₁ := laurent_diff hw 1
  have h₃ := laurent_diff hw 3
  unfold holRest
  fun_prop

end Magnetization.Certificate
