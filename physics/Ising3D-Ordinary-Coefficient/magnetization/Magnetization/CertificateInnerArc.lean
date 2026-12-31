import Magnetization.CertificateParam

/-!
# Lower bound on the inner semicircle in Section 5

Use the real parametrization of the majorant, with t from the quadratic
equation for the imaginary part. Tangent upper bounds on both square roots
reduce the comparison to a cubic on the nonnegative half-line.
-/

noncomputable section

namespace Magnetization.Certificate

open Real

private lemma slope_lower {t : ℝ} (ht : 0 ≤ t) : 1 - t/2 ≤ (√(1+t))⁻¹ := by
  rw [inv_eq_one_div]
  calc
    _ ≤ 1 / (1 + t/2) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg t]
    _ ≤ _ := one_div_le_one_div_of_le (by positivity) (sub_nonneg.mp (sqrt_error ht).1)

private lemma arc_arsinh_lower {x : ℝ} (hx : 0 ≤ x) :
    x * (1 - x^2/6) ≤ arsinh x := by
  have hm : Monotone (fun z : ℝ ↦ arsinh z - (z - z^3/6)) := by
    apply monotone_of_hasDerivAt_nonneg
      (f' := fun z ↦ (√(1+z^2))⁻¹ - (1 - 3*z^2/6))
    · intro z
      simpa [Pi.sub_def] using! (hasDerivAt_arsinh z).sub
        ((hasDerivAt_id' z).sub (((hasDerivAt_id' z).pow 3).div_const 6))
    · intro z
      dsimp
      linarith only [slope_lower (sq_nonneg z)]
  have h := hm hx
  simp at h
  linarith only [h]

private lemma inner_cubic {t : ℝ} (ht : 0 ≤ t) :
    (1 + (t - 17/100)/2) *
      (11/100 + 15/4 + (67/80)*(3*(17/100)-4*(t*(1-17/100+t)))) ≤
    (21/5)*(1-t/6) - (11/40)*(2*(1-17/100+t)-1)*(1+t/2) := by
  linarith only [ht, sq_nonneg (2*t-1/4), sq_nonneg t, pow_nonneg ht 3]

private lemma inner_base {a t : ℝ} (ha' : a^2 ≤ 17/100)
    (ht : 0 ≤ t) (he : a^2 = t*(1-17/100+t)) :
    0 ≤ (21/5) * arsinh (√t) - (11/40)*(2*(1-17/100+t)-1)*√t*√(1+t) -
      a * (11/100 + 15/4 + (67/80)*(3*(17/100)-4*a^2)) := by
  have hq : 0 ≤ 11/100 + 15/4 + (67/80)*(3*(17/100)-4*a^2) := by linarith only [ha']
  have hc : 0 ≤ 11/40*(2*(1-17/100+t)-1)*√t :=
    mul_nonneg (by linarith only [ht]) (sqrt_nonneg _)
  have hu : a ≤ √t * (1 + (t - 17/100)/2) := by
    apply le_of_sq_le_sq _ (mul_nonneg (sqrt_nonneg _) (by linarith only [ht]))
    rw [mul_pow, sq_sqrt ht, he]
    exact mul_le_mul_of_nonneg_left (by nlinarith only [sq_nonneg (t - 17/100)]) ht
  have h1 := mul_le_mul_of_nonneg_right hu hq
  have h2 := mul_le_mul_of_nonneg_left (sub_nonneg.mp (sqrt_error ht).1) hc
  have h3 := arc_arsinh_lower (sqrt_nonneg t)
  rw [sq_sqrt ht] at h3
  have h4 := mul_le_mul_of_nonneg_left (inner_cubic ht) (sqrt_nonneg t)
  rw [← he] at h4
  linarith only [h1, h2, h3, h4]

/-- At the inner radius the rational corrections both have coefficient one.
The arctangent term is zero in the totalized expression. The limiting angle
from the annulus contributes the additional height F. -/
theorem inner_majorant {w : ℂ} (hr : ‖w‖^2 = Inner.R) (ha : 0 < w.im) :
    0 ≤ majorant w := by
  have hR : Inner.R = 17/100 := by norm_num [Inner.R]
  have ha' : w.im^2 ≤ 17/100 := by
    rw [← hR, ← hr]
    exact pow_le_pow_left₀ ha.le ((le_abs_self _).trans (Complex.abs_im_le_norm w)) 2
  let t := angleVar (17/100) w.im
  have ht : 0 ≤ t := by
    unfold t angleVar
    have hu := le_sqrt (show (0 : ℝ) ≤ 1-17/100 by norm_num)
      (show 0 ≤ (1-17/100)^2 + 4*w.im^2 by positivity)
    exact div_nonneg (sub_nonneg.mpr (hu.mpr (by nlinarith [sq_nonneg w.im]))) (by norm_num)
  have he : w.im^2 = t*(1-17/100+t) := by
    unfold t angleVar
    linarith only [sq_sqrt (show 0 ≤ (1-17/100)^2 + 4*w.im^2 by positivity)]
  unfold majorant
  dsimp only
  rw [hr, hR, show g 1 (17/100) = 1 by norm_num [g],
    show g 3 (17/100) = 1 by norm_num [g], sub_self, div_zero, arctan_zero,
    mul_zero, add_zero, mul_one, mul_one]
  exact inner_base ha' ht he

end Magnetization.Certificate
