import Ising.Shared.Foundations.Prelude

/-!
# The magnetic frequency exponent in strip coordinates

The strip exponent admits a smooth extension from the positive half
of the strip across the real axis. Its slope there is `√2`.
-/

namespace Magnetization

open Real Set Filter
open scoped Topology

noncomputable def stripGrowth (v : ℝ) : ℝ := 2 * arcosh (√(1 / cos v))

@[simp] theorem stripGrowth_zero : stripGrowth 0 = 0 := by simp [stripGrowth]

private lemma cos_pos_half_strip {v : ℝ} (hv : v ∈ Ico (0 : ℝ) (π / 2)) :
    0 < cos v :=
  cos_pos_of_mem_Ioo ⟨(neg_lt_zero.mpr pi_div_two_pos).trans_le hv.1, hv.2⟩

theorem stripGrowth_mono : MonotoneOn stripGrowth (Ico 0 (π / 2)) := by
  intro v hv w hw hvw
  have cv := cos_pos_half_strip hv
  have cw := cos_pos_half_strip hw
  have hcos : cos w ≤ cos v :=
    antitoneOn_cos ⟨hv.1, hv.2.le.trans (half_lt_self pi_pos).le⟩
      ⟨hw.1, hw.2.le.trans (half_lt_self pi_pos).le⟩ hvw
  unfold stripGrowth
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply (arcosh_le_arcosh (by positivity) (by positivity)).mpr
  exact sqrt_le_sqrt (one_div_le_one_div_of_le cw hcos)

/-- The half-angle expression has no inverse hyperbolic cosine singularity at zero. -/
theorem stripGrowth_eq_arsinh {v : ℝ} (hv : v ∈ Ico (0 : ℝ) (π / 2)) :
    stripGrowth v = 2 * arsinh (√2 * sin (v / 2) / √(cos v)) := by
  have cv := cos_pos_half_strip hv
  have sv := sin_nonneg_of_nonneg_of_le_pi (div_nonneg hv.1 (by norm_num : (0 : ℝ) ≤ 2)) (by linarith [hv.2, pi_pos])
  have he : 1 + (√2 * sin (v / 2) / √(cos v)) ^ 2 = 1 / cos v := by
    rw [div_pow, mul_pow, sq_sqrt cv.le, sq_sqrt (by norm_num : (0:ℝ) ≤ 2),
      sin_sq_eq_half_sub, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    field_simp
    ring
  unfold stripGrowth
  rw [← he, ← cosh_arsinh, arcosh_cosh (arsinh_nonneg_iff.mpr
    (div_nonneg (mul_nonneg (sqrt_nonneg _) sv) (sqrt_nonneg _)))]

private theorem stripGrowth_smooth_derivative :
    HasDerivAt (fun v ↦ 2 * arsinh (√2 * sin (v / 2) / √(cos v))) (√2) 0 := by
  have hv := (((hasDerivAt_id' (0 : ℝ)).div_const 2).sin.const_mul (√2)).div
    ((hasDerivAt_cos 0).sqrt (by simp)) (by simp)
  simpa [smul_eq_mul, show 2 * (√2 * 2⁻¹) = √2 by ring] using (hv.arsinh.const_mul 2)

/-- The right derivative at the real axis in the form used in §4.3. -/
theorem tendsto_stripGrowth_div :
    Tendsto (fun v ↦ stripGrowth v / v) (𝓝[>] 0) (𝓝 (√2)) := by
  have h := (hasDerivAt_iff_tendsto_slope_left_right.mp stripGrowth_smooth_derivative).2
  apply h.congr'
  filter_upwards [Ioo_mem_nhdsGT pi_div_two_pos] with v hv
  simp [slope_def_field, stripGrowth_eq_arsinh (v := v) ⟨hv.1.le, hv.2⟩]

theorem stripGrowth_small :
    ∃ d : ℝ, 0 < d ∧ d < π / 2 ∧ ∀ v ∈ Icc (0 : ℝ) d,
      0.999 * √2 * v ≤ stripGrowth v ∧ stripGrowth v ≤ 1.001 * √2 * v := by
  have hs : (0 : ℝ) < √2 := by positivity
  have hg := tendsto_stripGrowth_div.eventually
    (Ioo_mem_nhds (show 0.999 * √2 < √2 by linarith) (show √2 < 1.001 * √2 by linarith))
  obtain ⟨d, hd, hd'⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    (inter_mem (Ioo_mem_nhdsGT pi_div_two_pos) hg)
  refine ⟨d, hd, (hd' (right_mem_Ioc.mpr hd)).1.2, ?_⟩
  rintro v ⟨hv, hvd⟩
  rcases hv.eq_or_lt with rfl | hv
  · simp
  have hv' : 0.999 * √2 < stripGrowth v / v ∧ stripGrowth v / v < 1.001 * √2 :=
    (hd' ⟨hv, hvd⟩).2
  exact ⟨(le_div_iff₀ hv).mp hv'.1.le, (div_le_iff₀ hv).mp hv'.2.le⟩

end Magnetization
