import Ising.Shared.Foundations.Prelude

/-!
# Cost of the absolute-value estimate in the Bernstein basis

In Section 4 the comparison near the positive saddle depends on two
quadratic terms in the angle. Using `x = 1 - cos φ` turns both into
first-order terms and the limit is the quotient of slopes at zero.
-/

open Filter Topology
noncomputable section
namespace Magnetization

private theorem angular_norm (t φ : ℝ) :
    ‖1 - (t : ℂ) * Complex.exp (φ * Complex.I)‖ =
      Real.sqrt ((1 - t)^2 + 2*t*(1 - Real.cos φ)) := by
  rw [← Real.sqrt_sq (norm_nonneg _), Complex.sq_norm, Complex.normSq_sub]
  congr 1
  simp [Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I,
    Complex.mul_re, Complex.exp_ofReal_mul_I_re]
  ring

private theorem angular_limit :
    Tendsto (fun φ : ℝ => 1 - Real.cos φ) (𝓝[≠] 0) (𝓝[≠] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have h : Tendsto (fun φ : ℝ => 1 - Real.cos φ) (𝓝[≠] 0) (𝓝 (1 - Real.cos 0)) :=
      (show Continuous (fun φ : ℝ => 1 - Real.cos φ) by fun_prop).continuousWithinAt
    simpa only [Real.cos_zero, sub_self] using h
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (Ioo_mem_nhds (neg_lt_zero.mpr Real.pi_pos) Real.pi_pos)] with φ hφ hπ
  have h := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (abs_lt.mpr hπ).le
      (abs_pos.mpr (show φ ≠ 0 from hφ))
  rw [Real.cos_abs, Real.cos_zero] at h
  exact (sub_pos.mpr h).ne'

private def bernsteinCost (t x : ℝ) :=
  6 * Real.log (Real.sqrt ((1-t)^2 + 2*t*x) + t)

private def inversionCost (t x : ℝ) :=
  Real.log (Real.sqrt ((1-t^2)^2 + 4*t^2*(x*(2-x))) / (1-t^2))

private theorem cost_limit {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    Tendsto (fun x => bernsteinCost t x / inversionCost t x) (𝓝[≠] 0)
      (𝓝 (3*(1-t)*(1+t)^2 / (2*t))) := by
  have hp := sub_pos.mpr ht'
  have hq : 0 < 1 - t^2 := by nlinarith
  have hF : HasDerivAt (bernsteinCost t) (6*t/(1-t)) 0 := by
    have hd := ((hasDerivAt_id' (0:ℝ)).const_mul (2*t)).const_add ((1-t)^2)
    have hs := (hd.sqrt (by simp [hp.ne'])).add_const t
    have hl := (hs.log (by simp [Real.sqrt_sq hp.le])).const_mul 6
    unfold bernsteinCost
    convert hl using 1
    simp only [mul_zero, add_zero, Real.sqrt_sq hp.le, sub_add_cancel]
    field_simp
  have hG : HasDerivAt (inversionCost t) (4*t^2/(1-t^2)^2) 0 := by
    have hi := hasDerivAt_id' (0:ℝ)
    have hd := ((hi.mul (hi.const_sub 2)).const_mul (4*t^2)).const_add ((1-t^2)^2)
    have hs := (hd.sqrt (by simp [hq.ne'])).div_const (1-t^2)
    have hl := hs.log (by simp [Real.sqrt_sq hq.le, hq.ne'])
    unfold inversionCost
    convert hl using 1
    simp [Real.sqrt_sq hq.le, hq.ne']
    field_simp
  have hlim := hF.tendsto_slope.div hG.tendsto_slope (by positivity)
  rw [show 6*t/(1-t) / (4*t^2/(1-t^2)^2) = 3*(1-t)*(1+t)^2/(2*t) by
    field_simp; ring] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hF0 : bernsteinCost t 0 = 0 := by simp [bernsteinCost, Real.sqrt_sq hp.le]
  have hG0 : inversionCost t 0 = 0 := by simp [inversionCost, Real.sqrt_sq hq.le, hq.ne']
  rw [Pi.div_apply, slope_def_field, slope_def_field, hF0, hG0, sub_zero, sub_zero, sub_zero]
  exact div_div_div_cancel_right₀ (show x ≠ 0 from hx) _ _

/-- The asymptotic cost comparison holds on the entire open unit interval. -/
theorem wang_comparison_limit {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    Tendsto (fun φ : ℝ =>
      let w := (t : ℂ) * Complex.exp (φ * Complex.I)
      6 * Real.log (‖1 - w‖ + ‖w‖) / Real.log (‖1 - w^2‖ / (1 - ‖w^2‖)))
      (𝓝[≠] 0) (𝓝 (3*(1-t)*(1+t)^2/(2*t))) := by
  refine ((cost_limit ht ht').comp angular_limit).congr (fun φ => ?_)
  have hs : ((t : ℂ) * Complex.exp (φ * Complex.I))^2 =
      ((t^2:ℝ) : ℂ) * Complex.exp (↑(2*φ : ℝ) * Complex.I) := by
    rw [mul_pow, sq (Complex.exp _), ← Complex.exp_add]
    push_cast
    ring_nf
  simp only [Function.comp_apply, bernsteinCost, inversionCost, norm_pow, norm_mul,
    Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht,
    mul_one, hs, angular_norm, Real.cos_two_mul]
  ring_nf

/-- In the range needed for inversion this cost is strictly greater than one. -/
theorem wang_comparison_gt_one {t : ℝ} (ht : 0 < t) (ht' : t ≤ Real.sqrt (2/3)) :
    1 < 3*(1-t)*(1+t)^2/(2*t) := by
  have hsq := (Real.le_sqrt' ht).mp ht'
  have hlt : t < 1 := by nlinarith
  rw [one_lt_div (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right hsq ht.le]

end Magnetization
