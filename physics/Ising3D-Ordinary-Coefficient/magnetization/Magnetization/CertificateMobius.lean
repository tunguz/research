import Magnetization.CertificateDerivative
import Magnetization.CertificateDisk

/-!
# The activity update on the outer circle

For a deleted neighbour the ratio lies in the disk of radius exp(−T). On
this disk the update maps into a disk with radius sinh J and centre of
modulus cosh J. The sum of these two quantities is exp J.
-/

noncomputable section

namespace Magnetization.Certificate.Outer

open Real

def T (s : ℝ) : ℝ := arsinh (√(s * d s))

def J (s : ℝ) : ℝ := arsinh (√(s / d s))

theorem J_pos {s : ℝ} (hs : 0 < s) : 0 < J s :=
  arsinh_pos_iff.mpr (sqrt_pos.mpr (div_pos hs (d_pos hs.le)))

theorem J_lt_T {s : ℝ} (hs : 0 < s) : J s < T s := by
  have hd := d_pos hs.le
  apply arsinh_lt_arsinh.mpr
  apply sqrt_lt_sqrt (by positivity)
  rw [div_lt_iff₀ hd, mul_assoc, ← sq, d_sq]
  nlinarith [mul_pos hs hd]

/-- The hyperbolic relation that pins down the image radius. -/
theorem sinh_T_mul_sinh_J {s : ℝ} (hs : 0 < s) : sinh (T s) * sinh (J s) = s := by
  have hd := d_pos hs.le
  rw [T, J, sinh_arsinh, sinh_arsinh, ← sqrt_mul (by positivity),
    show s * d s * (s / d s) = s ^ 2 by field_simp, sqrt_sq hs.le]

theorem update_radius {s : ℝ} (hs : 0 < s) {W : ℂ} (hd : ‖1 - W‖ = 2 * s) :
    ‖1 - W‖ * exp (-T s) / (1 - exp (-T s)^2) = sinh (J s) := by
  have ht := (J_pos hs).trans (J_lt_T hs)
  have hr : exp (-T s) < 1 := exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)
  have hr' : 0 < 1 - exp (-T s)^2 := by nlinarith [exp_pos (-T s)]
  have he : 1 - exp (-T s)^2 = 2 * exp (-T s) * sinh (T s) := by
    rw [sinh_eq, exp_neg]
    field_simp
  rw [div_eq_iff hr'.ne', he, hd]
  calc
    _ = 2 * (sinh (T s) * sinh (J s)) * exp (-T s) := by rw [sinh_T_mul_sinh_J hs]
    _ = _ := by ring

private lemma center_numerator (r : ℝ) {W : ℂ} (hw : ‖W‖ = 1) :
    ‖1 - W * (r : ℂ)^2‖^2 = (1 - r^2)^2 + (‖1 - W‖ * r)^2 := by
  have ident : ‖1 - W * (r : ℂ)^2‖^2 =
      (1 - r^2)^2 + (‖1 - W‖ * r)^2 + (‖W‖^2 - 1) * (r^4 - r^2) := by
    rw [mul_pow, Complex.sq_norm, Complex.sq_norm, Complex.sq_norm]
    simp only [← Complex.ofReal_pow, Complex.normSq_apply, Complex.sub_re,
      Complex.sub_im, Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [ident, hw]
  ring

theorem update_center {s : ℝ} (hs : 0 < s) {W : ℂ} (hw : ‖W‖ = 1)
    (hd : ‖1 - W‖ = 2 * s) :
    ‖(1 - W * (exp (-T s) : ℂ)^2) / (1 - (exp (-T s) : ℂ)^2)‖ = cosh (J s) := by
  have ht := (J_pos hs).trans (J_lt_T hs)
  have hr : exp (-T s) < 1 := exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)
  have hr' : 0 < 1 - exp (-T s)^2 := by nlinarith [exp_pos (-T s)]
  have he : ‖1 - (exp (-T s) : ℂ)^2‖ = 1 - exp (-T s)^2 := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr']
  apply (sq_eq_sq₀ (norm_nonneg _) (cosh_pos _).le).mp
  rw [norm_div, he, div_pow, center_numerator _ hw, cosh_sq', ← update_radius hs hd,
    div_pow, add_div, div_self (pow_ne_zero _ hr'.ne')]

/-- One neighbour update in the vertex-deletion argument. -/
theorem mobius_bound {s : ℝ} (hs : 0 < s) {W a : ℂ} (hw : ‖W‖ = 1)
    (hd : ‖1 - W‖ = 2 * s) (ha : ‖a‖ ≤ exp (-T s)) :
    ‖(1 + W * a) / (1 + a)‖ ≤ exp (J s) := by
  have ht := (J_pos hs).trans (J_lt_T hs)
  have hr : exp (-T s) < 1 := exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)
  have hu := disk_bound (W := W) (exp_pos _) hr ha
  rw [update_radius hs hd] at hu
  refine (norm_le_norm_add_norm_sub' _
    ((1 - W * (exp (-T s) : ℂ)^2) / (1 - (exp (-T s) : ℂ)^2))).trans ?_
  rw [update_center hs hw hd, ← cosh_add_sinh (J s)]
  exact add_le_add le_rfl hu

end Magnetization.Certificate.Outer
