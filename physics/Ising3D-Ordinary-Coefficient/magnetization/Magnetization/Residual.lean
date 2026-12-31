import Magnetization.Approximation
import Magnetization.TestComparison

/-!
# The uniform component of the Lee–Yang measure

This is the approximate-identity argument of Section 3. If the Poisson
integrals of the zero distribution have a common lower bound tending to
`M` as the field vanishes, the measure dominates `M` times uniform measure.
Pushing the comparison through the spectral variable yields the positive
residual required for the real row estimate.
-/

open MeasureTheory Filter Topology
namespace Magnetization

set_option maxHeartbeats 500000 in
private theorem test_slice
    {u ε C : ℝ} (hu : 0 < u) (hu1 : u < 1) (w : Circle)
    {f : Circle → ℝ} (hf : Continuous f)
    (happrox : ∀ z w, f z * poisson u z w ≤ (f w + ε) * poisson u z w + C * u) :
    (∫ z, f z * poisson u z w ∂uniformPhase) ≤ f w + ε + C * u := by
  have hfix : Continuous (fun z : Circle ↦ (z, w)) := by fun_prop
  have hc := (poisson_continuous hu hu1).comp hfix
  simp only [Function.comp_def] at hc
  have hk : Integrable (fun z ↦ poisson u z w) uniformPhase :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  calc
    _ ≤ ∫ z, (f w + ε) * poisson u z w + C * u ∂uniformPhase :=
      integral_mono ((hf.mul hc).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
        ((hk.const_mul (f w + ε)).add (integrable_const (C * u))) (fun z ↦ happrox z w)
    _ = _ := by
      rw [integral_add (hk.const_mul (f w + ε)) (integrable_const _), integral_const_mul,
        poisson_integral hu hu1]
      simp

private theorem test_bound {μ : Measure Circle} [IsProbabilityMeasure μ]
    {u m ε C : ℝ} (hu : 0 < u) (hu1 : u < 1)
    (hlower : ∀ z : Circle, m ≤ ∫ w, poisson u z w ∂μ)
    {f : Circle → ℝ} (hf : Continuous f) (h₀ : ∀ z, 0 ≤ f z)
    (happrox : ∀ z w, f z * poisson u z w ≤ (f w + ε) * poisson u z w + C * u) :
    m * (∫ z, f z ∂uniformPhase) ≤ (∫ w, f w ∂μ) + ε + C * u := by
  have hp := poisson_continuous hu hu1
  have hF : Integrable (fun p : Circle × Circle ↦ f p.1 * poisson u p.1 p.2)
      (uniformPhase.prod μ) :=
    ((hf.comp continuous_fst).mul hp).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hi : Integrable f μ := hf.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have hτ : Integrable f uniformPhase := hf.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  calc
    _ = ∫ z, m * f z ∂uniformPhase := (integral_const_mul _ _).symm
    _ ≤ ∫ z, ∫ w, f z * poisson u z w ∂μ ∂uniformPhase := by
      apply integral_mono (hτ.const_mul m) hF.integral_prod_left
      intro z
      change m * f z ≤ ∫ w, f z * poisson u z w ∂μ
      rw [integral_const_mul, mul_comm m]
      exact mul_le_mul_of_nonneg_left (hlower z) (h₀ z)
    _ = ∫ w, ∫ z, f z * poisson u z w ∂uniformPhase ∂μ :=
      integral_integral_swap (f := fun z w ↦ f z * poisson u z w) hF
    _ ≤ ∫ w, f w + ε + C * u ∂μ := by
      apply integral_mono hF.integral_prod_right
        ((hi.fun_add (integrable_const ε)).add (integrable_const _))
      exact fun w ↦ test_slice hu hu1 w hf happrox
    _ = _ := by
      rw [integral_add (hi.fun_add (integrable_const ε)) (integrable_const _),
        integral_add hi (integrable_const _)]
      simp

/-- A lower bound uniform in phase survives the weak limit as `u = tanh h ↓ 0`. -/
theorem uniformPhase_le_of_poisson {μ : Measure Circle} [IsProbabilityMeasure μ]
    {b : ℝ → ℝ} {M : ℝ} (hlim : Tendsto b (𝓝[>] 0) (𝓝 M))
    (h : ∀ u : ℝ, 0 < u → u < 1 → ∀ z : Circle, b u ≤ ∫ w, poisson u z w ∂μ) :
    ENNReal.ofReal M • uniformPhase ≤ μ := by
  rcases le_or_gt M 0 with hM | hM
  · rw [ENNReal.ofReal_eq_zero.mpr hM, zero_smul]
    exact Measure.zero_le μ
  have : IsFiniteMeasure (ENNReal.ofReal M • uniformPhase) :=
    ⟨by rw [smul_apply, measure_univ, smul_eq_mul, mul_one]; exact ENNReal.ofReal_lt_top⟩
  apply measure_le_of_continuous
  intro f hf h₀
  rw [integral_smul_measure, ENNReal.toReal_ofReal hM.le, smul_eq_mul]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨C, hC⟩ := poisson_approx hf hε
  have hzero : Tendsto (fun u : ℝ ↦ u) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hr : Tendsto (fun u : ℝ ↦ (∫ w, f w ∂μ) + ε + C * u) (𝓝[>] 0)
      (𝓝 ((∫ w, f w ∂μ) + ε)) := by
    simpa using (hzero.const_mul C).const_add ((∫ w, f w ∂μ) + ε)
  refine le_of_tendsto_of_tendsto (hlim.mul_const _) hr ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with u hu
  exact test_bound hu.1 hu.2 (h u hu.1 hu.2) hf h₀ (hC u hu.1 hu.2)

/-- Positive residual in the folded variable used for the moments. -/
theorem residual_of_poisson {μ : Measure Circle} [IsProbabilityMeasure μ]
    {b : ℝ → ℝ} {M : ℝ} (hlim : Tendsto b (𝓝[>] 0) (𝓝 M))
    (h : ∀ u : ℝ, 0 < u → u < 1 → ∀ z : Circle, b u ≤ ∫ w, poisson u z w ∂μ) :
    ENNReal.ofReal M • reference ≤ μ.map fold := by
  have hm : Measurable fold := by unfold fold; fun_prop
  have hmap := Measure.map_mono (uniformPhase_le_of_poisson hlim h) hm
  rwa [Measure.map_smul _ hm.aemeasurable, uniformPhase_map] at hmap

theorem residual_of_half {μ : Measure Circle} [IsProbabilityMeasure μ] {M : ℝ}
    (h : ∀ u : ℝ, 0 < u → u < 1 → ∀ z : Circle, M ≤ ∫ w, poisson u z w ∂μ) :
    ENNReal.ofReal M • reference ≤ μ.map fold :=
  residual_of_poisson tendsto_const_nhds h

end Magnetization
