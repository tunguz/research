import Magnetization.FourierMeshStep
import Magnetization.FourierDenom

/-!
# Limit of the zero-mode-deleted Fourier sum

On a cell sampled at nonzero frequency q, every k satisfies ‖k‖ ≤ 2 ‖q‖.
Consequently the step kernels have a common integrable inverse-square
majorant. This proves convergence and a uniform linear small-frequency
estimate, without taking a limit at the singularity itself.
-/

noncomputable section
namespace Magnetization.Fourier

open MeasureTheory Filter Topology Real

private theorem mesh_majorant (x : Site) {N : ℕ} (hN : 0 < N) {m : Fin 3 → Fin N}
    {k : Momentum} (hk : k ∈ meshCell N m) (hk0 : k ≠ 0) :
    ‖integrand x (mesh N m)‖ ≤ π ^ 2 * (‖k‖ ^ 2)⁻¹ := by
  by_cases hm : mesh N m = 0
  · rw [norm_integrand, hm, symbol_zero, inv_zero]
    positivity
  have hkpos := norm_pos_iff.mpr hk0
  calc
    _ ≤ _ := norm_integrand_le x (mesh_mem hN m)
    _ = π ^ 2 * ((2 * ‖mesh N m‖) ^ 2)⁻¹ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (inv_anti₀ (by positivity)
        (pow_le_pow_left₀ (norm_nonneg _) (norm_le_two_mul_mesh hN hk hm) 2)) (sq_nonneg _)

private theorem ae_meshStep_bound (x : Site) (N : ℕ) :
    ∀ᵐ k ∂(volume.restrict zone), ‖meshStep N (integrand x) k‖ ≤ π ^ 2 * (‖k‖ ^ 2)⁻¹ := by
  rcases eq_zero_or_pos N with rfl | hN
  · apply Eventually.of_forall
    intro k
    simp only [meshStep, Finset.univ_eq_empty, Finset.sum_empty, norm_zero]
    positivity
  filter_upwards [ae_mem_meshCell hN, ae_zone_ne_zero] with k hcell hk0
  obtain ⟨m, hm⟩ := hcell
  rw [meshStep_eq hm]
  exact mesh_majorant x hN hm hk0

/-- The finite Fourier sum converges to the normalized three-dimensional
Green integral along all side lengths. -/
theorem mesh_limit (x : Site) : Tendsto (fun L => meshSum L x) atTop (𝓝 (D x)) := by
  have ht : Tendsto (fun N => ∫ k in zone, meshStep N (integrand x) k)
      atTop (𝓝 (∫ k in zone, integrand x k)) :=
    tendsto_integral_of_dominated_convergence (fun k => π ^ 2 * (‖k‖ ^ 2)⁻¹)
      (fun N => (meshStep_integrableOn N (integrand x)).aestronglyMeasurable)
      (inv_sq_integrableOn.const_mul _) (ae_meshStep_bound x)
      (ae_meshStep_tendsto fun _ hk hk0 => integrand_continuousAt x hk hk0)
  refine (ht.div_const (((2 * π)^3 : ℝ) : ℂ)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  rw [setIntegral_meshStep hN, Complex.real_smul, meshWidth, meshSum]
  push_cast
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hn : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  field_simp

/-- Uniform absolute contribution of the low frequencies, with the
zero mode explicitly omitted and the usual torus normalization.
The union of the corresponding cells lies in the ball of radius 2ε. -/
theorem mesh_low_frequency_le (x : Site) {N : ℕ} (hN : 0 < N) {ε : ℝ} (hε : 0 ≤ ε) :
    (∑ m : Fin 3 → Fin N with 0 < ‖mesh N m‖ ∧ ‖mesh N m‖ ≤ ε,
      ‖integrand x (mesh N m)‖) / (N : ℝ)^3 ≤ 6 / π * ε := by
  let f (q : Momentum) := if 0 < ‖q‖ ∧ ‖q‖ ≤ ε then ‖integrand x q‖ else 0
  let g (k : Momentum) := π ^ 2 * (‖k‖ ^ 2)⁻¹
  let B := Metric.closedBall (0 : Momentum) (2 * ε)
  have hB : MeasurableSet B := measurableSet_closedBall
  have hg : IntegrableOn g B := (inv_sq_integrableOn_closedBall _).const_mul _
  have hg0 (k : Momentum) : 0 ≤ g k := by unfold g; positivity
  have hbound : meshStep N f ≤ᵐ[volume.restrict zone] B.indicator g := by
    filter_upwards [ae_mem_meshCell hN, ae_zone_ne_zero] with k hcell hk0
    obtain ⟨m, hm⟩ := hcell
    rw [meshStep_eq hm]
    unfold f
    split
    · next h =>
      have hkB : k ∈ B := by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact (norm_le_two_mul_mesh hN hm (norm_pos_iff.mp h.1)).trans
          (mul_le_mul_of_nonneg_left h.2 zero_le_two)
      rw [Set.indicator_of_mem hkB]
      exact mesh_majorant x hN hm hk0
    · exact Set.indicator_nonneg (fun k _ => hg0 k) k
  have hmass : (∫ k in zone, meshStep N f k) ≤ π ^ 2 * (24 * (2 * ε)) := by
    calc
      _ ≤ ∫ k in zone, B.indicator g k := integral_mono_ae (meshStep_integrableOn N f)
        (hg.integrable_indicator hB).integrableOn hbound
      _ ≤ ∫ k in B, g k := by
        rw [setIntegral_indicator hB]
        exact setIntegral_mono_set hg (Eventually.of_forall hg0)
          (Eventually.of_forall fun _ hk => hk.2)
      _ = _ := by
        unfold B g
        rw [integral_const_mul, integral_inv_sq_closedBall (by positivity)]
  calc
    _ = (∫ k in zone, meshStep N f k) / (2 * π)^3 := by
      rw [setIntegral_meshStep hN, smul_eq_mul, meshWidth, Finset.sum_filter]
      unfold f
      field_simp
    _ ≤ _ := (div_le_div_of_nonneg_right hmass (by positivity : 0 ≤ (2 * π)^3)).trans_eq
      (by field_simp; ring)

end Magnetization.Fourier
