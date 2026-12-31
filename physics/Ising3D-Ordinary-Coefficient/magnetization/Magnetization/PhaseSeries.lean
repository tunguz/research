import Magnetization.PhaseAverage
import Magnetization.PhaseGeometric

/-! # The angular Fourier series after averaging over Lee–Yang zeros -/

open MeasureTheory

noncomputable section
namespace Magnetization

/-- The radial Poisson kernel turns each cosine moment into a Fourier coefficient
damped by the corresponding power of `r = (1-u)/(1+u)`. Symmetry eliminates
the sine terms. The absolute geometric bound justifies termwise integration. -/
theorem poisson_integral_series {μ : Measure Circle} [IsProbabilityMeasure μ]
    (hinv : μ.map (fun z ↦ z⁻¹) = μ) {u : ℝ} (hu : 0 < u) (hu1 : u < 1) (z : Circle) :
    (∫ w, poisson u z w ∂μ) = 1 + 2 * ∑' m : ℕ,
      (∫ w : Circle, ((w : ℂ) ^ (m+1)).re ∂μ) * ((1-u)/(1+u))^(m+1) *
        Real.cos (((m+1 : ℕ):ℝ) * (z : ℂ).arg) := by
  let r := (1-u)/(1+u)
  let F (m : ℕ) (w : Circle) := ((↑(z / w) : ℂ) ^ (m + 1)).re * r^(m+1)
  have hr : 0 ≤ r := div_nonneg (sub_nonneg.mpr hu1.le) (by positivity)
  have hr1 : r < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hs : Summable (fun m : ℕ ↦ r^(m+1)) :=
    (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one hr hr1)
  have hc (m : ℕ) : Continuous (F m) := by unfold F; fun_prop
  have hb (m : ℕ) (w : Circle) : ‖F m w‖ ≤ r^(m+1) := by
    unfold F
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hr _)]
    refine mul_le_of_le_one_left (pow_nonneg hr _) ?_
    exact (Complex.abs_re_le_norm _).trans (by rw [norm_pow, Circle.norm_coe, one_pow])
  have hi : Integrable (fun w ↦ ∑' m, F m w) μ :=
    (continuous_tsum hc hs hb).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hi' : HasSum (fun m ↦ ∫ w, F m w ∂μ) (∫ w, (∑' m, F m w) ∂μ) :=
    hasSum_integral_of_dominated_convergence (fun m _ ↦ r^(m+1))
      (fun m ↦ (hc m).aestronglyMeasurable)
      (fun m ↦ Filter.Eventually.of_forall (hb m))
      (Filter.Eventually.of_forall (fun _ ↦ hs))
      (integrable_const _)
      (Filter.Eventually.of_forall (fun w ↦ (hs.of_norm_bounded (fun m ↦ hb m w)).hasSum))
  have hp : poisson u z = fun w ↦ 1 + 2 * ∑' m, F m w :=
    funext (phase_geometric hu hu1 z)
  rw [hp, integral_add (integrable_const _) (hi.const_mul 2), integral_const, probReal_univ,
    one_smul, integral_const_mul, ← hi'.tsum_eq]
  congr 2
  refine tsum_congr fun m ↦ ?_
  unfold F r
  rw [integral_mul_const, phase_average hinv, mul_right_comm]
end Magnetization
