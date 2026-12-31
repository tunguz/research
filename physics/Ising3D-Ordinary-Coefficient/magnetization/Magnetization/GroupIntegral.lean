import Magnetization.Groups
import Magnetization.Approximation

/-!
# Real frequency groups as integrals

The nonconstant Fourier modes have zero uniform mean. A pointwise Poisson
majorant for their sum can therefore be integrated against just the residual
after subtraction of the uniform part of the Lee–Yang measure.
-/

open MeasureTheory Polynomial
namespace Magnetization
noncomputable section

/-- Every positive-frequency cosine has zero mean under the uniform phase. -/
theorem uniformPhase_cosine {j : ℕ} (hj : 0 < j) :
    (∫ z : Circle, ((z : ℂ) ^ j).re ∂uniformPhase) = 0 := by
  let w := Circle.exp (Real.pi / j)
  have hneg : (w : ℂ) ^ j = -1 := by
    have h : (j : ℝ) ≠ 0 := by positivity
    unfold w
    rw [← Circle.coe_pow, ← Circle.exp_natCast_mul,
      mul_div_cancel₀ _ h, Circle.coe_exp, Complex.exp_pi_mul_I]
  have ht := uniformPhase_rotate w (f := fun z ↦ ((z : ℂ) ^ j).re) (by fun_prop)
  simp only [Circle.coe_div, div_pow, hneg, div_neg, div_one, Complex.neg_re, integral_neg] at ht
  linarith

/-- A positive majorant on the residual measure, applied with both signs. -/
theorem residual_abs_le {μ : Measure Circle} [IsProbabilityMeasure μ]
    {m : ℝ} (hm : 0 ≤ m) (hres : ENNReal.ofReal m • uniformPhase ≤ μ)
    {f g : Circle → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hzero : (∫ z, f z ∂uniformPhase) = 0) (hfg : ∀ z, |f z| ≤ g z) :
    |∫ z, f z ∂μ| ≤ (∫ z, g z ∂μ) - m * ∫ z, g z ∂uniformPhase := by
  have hi : Integrable f μ :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hj : Integrable g μ :=
    hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hp : 0 ≤ᵐ[μ] (g + f) :=
    Filter.Eventually.of_forall fun z ↦ show 0 ≤ g z + f z by linarith [(abs_le.mp (hfg z)).1]
  have hn : 0 ≤ᵐ[μ] (g - f) :=
    Filter.Eventually.of_forall fun z ↦ sub_nonneg.mpr (abs_le.mp (hfg z)).2
  have hplus := integral_mono_measure hres hp (hj.add hi)
  have hminus := integral_mono_measure hres hn (hj.sub hi)
  rw [integral_add' (hj.mono_measure hres) (hi.mono_measure hres), integral_add' hj hi,
    integral_smul_measure, integral_smul_measure, ENNReal.toReal_ofReal hm, smul_eq_mul,
    smul_eq_mul, hzero] at hplus
  rw [integral_sub' (hj.mono_measure hres) (hi.mono_measure hres), integral_sub' hj hi,
    integral_smul_measure, integral_smul_measure, ENNReal.toReal_ofReal hm, smul_eq_mul,
    smul_eq_mul, hzero] at hminus
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The cosine polynomial of one group. -/
def groupWave (n i : ℕ) (z : Circle) : ℝ :=
  2 * ∑ j ∈ Finset.Icc 1 n, groupCoeff n i j * ((z : ℂ)^j).re

theorem continuous_groupWave (n i : ℕ) : Continuous (groupWave n i) := by
  unfold groupWave
  fun_prop

theorem groupWave_integral (μ : Measure Circle) [IsProbabilityMeasure μ] (n i : ℕ) :
    (∫ z, groupWave n i z ∂μ) =
      2 * ∑ j ∈ Finset.Icc 1 n, groupCoeff n i j * (∫ z : Circle, ((z : ℂ)^j).re ∂μ) := by
  have hi (j : ℕ) : Integrable (fun z : Circle ↦ groupCoeff n i j * ((z : ℂ)^j).re) μ := by
    apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
    fun_prop
  unfold groupWave
  rw [integral_const_mul, integral_finsetSum _ (fun j _ ↦ hi j)]
  simp only [integral_const_mul]

theorem groupWave_mean_zero (n i : ℕ) : (∫ z, groupWave n i z ∂uniformPhase) = 0 := by
  rw [groupWave_integral, Finset.sum_eq_zero (fun j hj ↦ ?_), mul_zero]
  rw [uniformPhase_cosine (Finset.mem_Icc.mp hj).1, mul_zero]

theorem frequencyGroup_integral {μ : Measure Circle} [IsProbabilityMeasure μ]
    {U : ℕ → ℝ[X]} {n : ℕ} (i : ℕ) {y : ℝ}
    (hU : ∀ j ∈ Finset.Icc 1 n,
      (U j).eval y = 2 * ∫ z : Circle, ((z : ℂ)^j).re ∂μ) :
    (frequencyGroup U n i).eval y = ∫ z, groupWave n i z ∂μ := by
  rw [frequencyGroup, eval_finsetSum, groupWave_integral, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [eval_smul, smul_eq_mul, hU j hj]
  ring

theorem frequencyGroup_integral_le {μ : Measure Circle} [IsProbabilityMeasure μ]
    {U : ℕ → ℝ[X]} {n i : ℕ} {y m u A : ℝ}
    (hu : 0 < u) (hu1 : u < 1) (hm : 0 ≤ m)
    (hres : ENNReal.ofReal m • uniformPhase ≤ μ)
    (hU : ∀ j ∈ Finset.Icc 1 n, (U j).eval y = 2 * ∫ z : Circle, ((z : ℂ)^j).re ∂μ)
    (hk : ∀ z, |groupWave n i z| ≤ A * poisson u z 1) :
    |(frequencyGroup U n i).eval y| ≤ A * ((∫ z, poisson u z 1 ∂μ) - m) := by
  have hfix : Continuous (fun z : Circle ↦ (z, (1 : Circle))) := by fun_prop
  have hc := (poisson_continuous hu hu1).comp hfix
  simp only [Function.comp_def] at hc
  have hg : Continuous (fun z ↦ A * poisson u z 1) := continuous_const.mul hc
  have hb := residual_abs_le hm hres (continuous_groupWave n i) hg (groupWave_mean_zero n i) hk
  rw [integral_const_mul, integral_const_mul, poisson_integral hu hu1] at hb
  rw [frequencyGroup_integral i hU]
  linarith

/-- Integrate the kernel estimate at every finite coupling. Continuity of the
polynomial extends the resulting uniform inequality to `y = 0` without
assuming any identification of a zero-temperature spectral measure. -/
theorem frequencyGroup_uniform {U : ℕ → ℝ[X]} {n i : ℕ} {A D : ℝ}
    (hn : 0 < n) (hA : 0 ≤ A)
    (hk : ∀ z, |groupWave n i z| ≤ A * poisson (Real.tanh (1 / Real.sqrt n)) z 1)
    (hspec : ∀ y ∈ Set.Ioo (0 : ℝ) 1, ∃ μ : Measure Circle, IsProbabilityMeasure μ ∧
      ∃ m : ℝ, 0 ≤ m ∧ ENNReal.ofReal m • uniformPhase ≤ μ ∧
      (∀ j ∈ Finset.Icc 1 n, (U j).eval y = 2 * ∫ z : Circle, ((z : ℂ)^j).re ∂μ) ∧
      (∫ z, poisson (Real.tanh (1 / Real.sqrt n)) z 1 ∂μ) - m ≤ D) :
    ∀ y ∈ Set.Ico (0 : ℝ) 1, |(frequencyGroup U n i).eval y| ≤ A * D := by
  have hu : 0 < Real.tanh (1 / Real.sqrt n) := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.mpr (by positivity)) (Real.cosh_pos _)
  have hc : IsClosed {y : ℝ | |(frequencyGroup U n i).eval y| ≤ A * D} :=
    isClosed_le (frequencyGroup U n i).continuous.abs continuous_const
  intro y hy
  have hmem : y ∈ closure (Set.Ioo (0 : ℝ) 1) := by
    rw [closure_Ioo zero_ne_one]
    exact ⟨hy.1, hy.2.le⟩
  refine closure_minimal ?_ hc hmem
  intro x hx
  obtain ⟨μ, hμ, m, hm, hres, hU, hD⟩ := hspec x hx
  exact (frequencyGroup_integral_le hu (Real.tanh_lt_one _) hm hres hU hk).trans
    (mul_le_mul_of_nonneg_left hD hA)

end
end Magnetization
