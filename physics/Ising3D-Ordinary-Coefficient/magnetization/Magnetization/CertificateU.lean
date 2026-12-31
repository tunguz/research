import Magnetization.CertificateParam

/-!
# A holomorphic function for the first two terms of the majorant

In the upper half of the open unit disk both arguments of the principal
branches have positive real part. Writing `w = kq + i cs` with
`c² + k² = 1`, `q² - s² = 1` gives `√(1-w²) = cq - i ks`.
-/

noncomputable section

namespace Magnetization.Certificate

open Real
open Complex (I)

/-- Its real part is the paper's harmonic function U. -/
def holU (w : ℂ) : ℂ :=
  (21/5) * Complex.log (Complex.sqrt (1-w^2) - I*w) +
    (11/40) * I * w * Complex.sqrt (1-w^2)

private theorem nonneg_re_root (z : ℂ) : 0 ≤ (Complex.sqrt z).re := by
  rw [Complex.sqrt, Complex.cpow_inv_two_re]
  exact sqrt_nonneg _

theorem holU_diff {w : ℂ} (hr : ‖w‖ < 1) (ha : 0 < w.im) :
    DifferentiableAt ℂ holU w := by
  have h₁ : 1 - w^2 ∈ Complex.slitPlane := by
    left
    rw [Complex.sub_re, Complex.one_re, sub_pos]
    refine lt_of_le_of_lt ((le_abs_self _).trans (Complex.abs_re_le_norm _)) ?_
    rw [norm_pow]
    nlinarith [norm_nonneg w]
  have h₂ : Complex.sqrt (1-w^2) - I*w ∈ Complex.slitPlane := by
    left
    rw [Complex.sub_re, Complex.I_mul_re]
    linarith [nonneg_re_root (1-w^2)]
  unfold holU
  fun_prop (disch := assumption)

private theorem root_coordinates {w : ℂ} {c k q s : ℝ}
    (hx : w.re = k*q) (ha : w.im = c*s)
    (hc : 0 < c) (hq : 0 < q)
    (hcircle : c^2 + k^2 = 1) (hhyp : q^2 - s^2 = 1) :
    Complex.sqrt (1-w^2) = ⟨c*q, -(k*s)⟩ := by
  let D : ℂ := ⟨c*q, -(k*s)⟩
  have hd : D^2 = 1-w^2 := by
    apply Complex.ext <;> simp only [D, pow_two, Complex.mul_re, Complex.mul_im, Complex.sub_re,
      Complex.sub_im, Complex.one_re, Complex.one_im, hx, ha]
    · linear_combination (q^2 - s^2) * hcircle + hhyp
    · ring
  have he : (Complex.sqrt (1-w^2))^2 = D^2 := by
    rw [hd, Complex.sqrt, Complex.cpow_ofNat_inv_pow]
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ he with h | h
  · exact h
  · have hnn := nonneg_re_root (1-w^2)
    rw [h, Complex.neg_re] at hnn
    exact absurd (mul_pos hc hq) (not_lt_of_ge (neg_nonneg.mp hnn))

private theorem holU_at_coordinates {w : ℂ} {c k q s : ℝ}
    (hx : w.re = k*q) (ha : w.im = c*s)
    (hc : 0 < c) (hq : 0 < q) (hs : 0 ≤ s)
    (hcircle : c^2 + k^2 = 1) (hhyp : q^2 - s^2 = 1) :
    (holU w).re = (21/5) * arsinh s - (11/40) * (2*c^2 - 1) * s * q := by
  have hd := root_coordinates hx ha hc hq hcircle hhyp
  have hn : ‖Complex.sqrt (1-w^2) - I*w‖ = s+q := by
    rw [Complex.norm_eq_sqrt_sq_add_sq, Complex.sub_re, Complex.sub_im, hd,
      Complex.I_mul_re, Complex.I_mul_im, hx, ha]
    change √((c*q - -(c*s))^2 + (-(k*s) - k*q)^2) = s+q
    rw [show (c*q - -(c*s))^2 + (-(k*s) - k*q)^2 = (s+q)^2 by
      linear_combination (s+q)^2 * hcircle, sqrt_sq (by positivity)]
  have hl : (Complex.log (Complex.sqrt (1-w^2) - I*w)).re = arsinh s := by
    rw [Complex.log_re, hn, arsinh, show 1+s^2=q^2 by linarith, sqrt_sq hq.le]
  unfold holU
  rw [show (21/5 : ℂ) = ((21/5 : ℝ) : ℂ) by norm_num,
    show (11/40 : ℂ) = ((11/40 : ℝ) : ℂ) by norm_num]
  simp only [Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, hl, hx, ha, zero_mul, sub_zero]
  rw [hd]
  dsimp only
  linear_combination (11/40)*s*q * hcircle

private lemma angleVar_facts {r a : ℝ} (hr : r < 1) :
    0 ≤ angleVar r a ∧ (1-r+angleVar r a)*angleVar r a = a^2 := by
  have h₁ : 1 - r ≤ √((1-r)^2 + 4*a^2) :=
    (le_sqrt (by linarith) (by positivity)).mpr (by nlinarith [sq_nonneg a])
  unfold angleVar
  refine ⟨div_nonneg (sub_nonneg.mpr h₁) (by norm_num), ?_⟩
  linear_combination sq_sqrt (show 0 ≤ (1-r)^2 + 4*a^2 by positivity) / 4

theorem holU_re_nonneg_im {w : ℂ} (hr : ‖w‖ < 1) (ha : 0 ≤ w.im) :
    (holU w).re = (21/5) * arsinh (√(angleVar (‖w‖^2) w.im)) -
      (11/40) * (2*(1-‖w‖^2 + angleVar (‖w‖^2) w.im)-1) *
        √(angleVar (‖w‖^2) w.im) * √(1 + angleVar (‖w‖^2) w.im) := by
  let r := ‖w‖^2
  let t := angleVar r w.im
  have hr' : r < 1 := by unfold r; nlinarith [norm_nonneg w]
  have ht : 0 ≤ t := (angleVar_facts (a := w.im) hr').1
  have hta : (1-r+t)*t = w.im^2 := (angleVar_facts hr').2
  let s := √t
  let q := √(1+t)
  let c := √(1-r+t)
  let k := w.re/q
  have he : 0 < 1-r+t := by linarith
  have hs : 0 ≤ s := sqrt_nonneg _
  have hc : 0 < c := sqrt_pos.mpr he
  have hq : 0 < q := sqrt_pos.mpr (by positivity)
  have hc2 : c^2 = 1-r+t := sq_sqrt he.le
  have hq2 : q^2 = 1+t := sq_sqrt (by positivity)
  have hs2 : s^2 = t := sq_sqrt ht
  have hx : w.re = k*q := (div_mul_cancel₀ _ hq.ne').symm
  have hi : w.im = c*s := by
    apply (sq_eq_sq₀ ha (mul_nonneg hc.le hs)).mp
    rw [mul_pow, hc2, hs2, hta]
  have hnorm : r = w.re^2 + w.im^2 := by
    rw [show r = ‖w‖^2 from rfl, Complex.sq_norm, Complex.normSq_apply]
    ring
  have hcircle : c^2 + k^2 = 1 := by
    rw [hc2, show k = w.re / q from rfl, div_pow, hq2]
    field_simp
    linarith only [hnorm, hta]
  have hh := holU_at_coordinates hx hi hc hq hs hcircle (by rw [hs2, hq2]; ring)
  rw [hc2] at hh
  exact hh

theorem holU_re {w : ℂ} (hr : ‖w‖ < 1) (ha : 0 < w.im) :
    (holU w).re = (21/5) * arsinh (√(angleVar (‖w‖^2) w.im)) -
      (11/40) * (2*(1-‖w‖^2 + angleVar (‖w‖^2) w.im)-1) *
        √(angleVar (‖w‖^2) w.im) * √(1 + angleVar (‖w‖^2) w.im) :=
  holU_re_nonneg_im hr ha.le

end Magnetization.Certificate
