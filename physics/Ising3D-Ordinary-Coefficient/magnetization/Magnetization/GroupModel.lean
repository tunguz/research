import Magnetization.Localization
import Magnetization.GroupIntegral
import Magnetization.GroupKernel
import Magnetization.Bridge
import Magnetization.RealRow

/-!
# Real-axis frequency-group estimate for the cubic Ising model

The Newton sums are the cosine moments of the infinite-volume Lee–Yang
measure. Its Poisson integral at the positive-real point is the field
magnetization. Combining these two identifications with the positive
residual and the kernel estimate gives the first inequality of the
block lemma in Section 4.
-/

open MeasureTheory Polynomial IsingGalois Ising3D

namespace Magnetization

theorem amplitude_eq_moment {y : ℝ} (hy : y ∈ Set.Ioc (0 : ℝ) 1) {j : ℕ} (hj : 0 < j) :
    (amplitude j).eval y =
      2 * ∫ z : Circle, ((z : ℂ)^j).re ∂(exAG_mu (p2F_K y)) := by
  have hq := exAE_q_eval_y j (p2F_K y)
  rw [p2F_y_K y hy.1] at hq
  rw [amplitude, eval_smul, smul_eq_mul, eval_map, ← aeval_def, ch_G_eq j hj,
    ← algebraMap_int_eq, Polynomial.aeval_map_algebraMap, hq,
    (exAG_mu_spec _ (p2F_K_nonneg y hy)).2.2 j hj]

theorem poisson_eq_field {y h : ℝ} (hy : y ∈ Set.Ioc (0 : ℝ) 1) (hh : 0 < h) :
    (∫ z, poisson (Real.tanh h) z 1 ∂(exAG_mu (p2F_K y))) = magnetization y h := by
  obtain ⟨hi, hi'⟩ := exAG_mag_formula _ (p2F_K_nonneg y hy) h hh
  rw [chP_aux_magnetization_eq y hy.1 hy.2, hi',
    exAG_integral_nu _ _ hi.aestronglyMeasurable, ← integral_const_mul]
  simp only [poisson, div_one, fold, ← mul_div_assoc, mul_one]

/-- The constant is independent of the temperature, order and group. -/
theorem real_groups : RealGroups := by
  obtain ⟨C, hC, hK⟩ := group_kernel_bound
  refine ⟨C, hC, fun n hn i ha ↦ ?_⟩
  refine frequencyGroup_uniform hn (by positivity) (hK hn i ha) ?_
  intro y hy
  have hy' : y ∈ Set.Ioc (0 : ℝ) 1 := ⟨hy.1, hy.2.le⟩
  have hh : 0 < 1 / Real.sqrt n := by positivity
  have hm : 0 ≤ spontaneousMag y := by
    rw [chA_aux_spontaneousMag y hy.1 hy.2.le]
    exact spontaneousMagnetization_nonneg _
  refine ⟨exAG_mu (p2F_K y), inferInstance, spontaneousMag y, hm,
    uniformPhase_le_ising hy.1 hy.2.le, fun j hj ↦ amplitude_eq_moment hy' (Finset.mem_Icc.mp hj).1, ?_⟩
  rw [poisson_eq_field hy' hh]
  exact le_response hy' hh

end Magnetization
