import Magnetization.PhaseSeries
import Magnetization.Residual

/-!
# The thermodynamic limit of the phase comparison

At a fixed activity radius below one, geometric domination allows the torus
limit to pass through the series. Stabilization is only required coefficient
by coefficient.
-/
open MeasureTheory Filter Topology

noncomputable section
namespace Magnetization

private theorem shift_density {H : ℕ → ℝ} {V r : ℝ} (h0 : H 0 = 0)
    (hH : ∀ m, |H m| ≤ V) (hr : 0 < r) (hr1 : r < 1) (θ : ℝ) :
    1 - 2 / V * (∑' m : ℕ, H m * r ^ m * Real.cos (m * θ)) =
    1 + 2 * ∑' m : ℕ, (-H (m+1) / V) * r ^ (m+1) * Real.cos (((m+1 : ℕ):ℝ) * θ) := by
  have hs : Summable (fun m : ℕ ↦ H m * r ^ m * Real.cos (m * θ)) := by
    refine ((summable_geometric_of_lt_one hr.le hr1).mul_left V).of_norm_bounded ?_
    intro m
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (pow_pos hr _)]
    exact (mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)).trans
      (mul_le_mul_of_nonneg_right (hH m) (by positivity))
  rw [hs.tsum_eq_zero_add, h0, zero_mul, zero_mul, zero_add, sub_eq_add_neg]
  congr 1
  rw [← tsum_mul_left, ← tsum_neg, ← tsum_mul_left]
  exact tsum_congr fun m ↦ by ring

theorem phase_limit {μ : Measure Circle} [IsProbabilityMeasure μ]
    (hinv : μ.map (fun z ↦ z⁻¹) = μ)
    {T : ℕ → ℕ → ℝ} {V : ℕ → ℝ} (hV : ∀ L, 0 < V L)
    (h0 : ∀ L, T L 0 = 0) (hbound : ∀ L m, |T L m| ≤ V L)
    (hstable : ∀ m : ℕ, ∀ᶠ L in atTop, -T L (m+1) / V L =
      ∫ w : Circle, ((w : ℂ) ^ (m+1)).re ∂μ)
    {u : ℝ} (hu : 0 < u) (hu1 : u < 1) (z : Circle) :
    Tendsto (fun L ↦ 1 - 2 / V L *
        ∑' m : ℕ, T L m * ((1-u)/(1+u))^m * Real.cos (m * (z:ℂ).arg)) atTop
      (𝓝 (∫ w, poisson u z w ∂μ)) := by
  let r := (1-u)/(1+u)
  have hr : 0 < r := div_pos (sub_pos.mpr hu1) (by positivity)
  have hr1 : r < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hs : Summable (fun m : ℕ ↦ r^(m+1)) :=
    (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one hr.le hr1)
  let θ := (z:ℂ).arg
  let f := fun L m : ℕ ↦ -T L (m+1) / V L * r^(m+1) * Real.cos (((m+1 : ℕ):ℝ)*θ)
  let g := fun m : ℕ ↦ (∫ w : Circle, ((w:ℂ)^(m+1)).re ∂μ) * r^(m+1) *
    Real.cos (((m+1 : ℕ):ℝ)*θ)
  have ht : Tendsto (fun L ↦ ∑' m, f L m) atTop (𝓝 (∑' m, g m)) := by
    refine tendsto_tsum_of_dominated_convergence (f := f) (g := g) hs ?_ ?_
    · intro m
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hstable m] with L hL
      simp only [f, g, hL]
    · filter_upwards with L m
      have hv := hV L
      have hq : |T L (m+1)| / V L ≤ 1 := (div_le_one (hV L)).mpr (hbound _ _)
      unfold f
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_div, abs_neg, abs_of_pos (hV L),
        abs_of_pos (pow_pos hr _)]
      exact (mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)).trans
        (mul_le_of_le_one_left (by positivity) hq)
  rw [poisson_integral_series hinv hu hu1]
  refine (tendsto_const_nhds.add (tendsto_const_nhds.mul ht)).congr ?_
  intro L
  exact (shift_density (h0 L) (hbound L) hr hr1 θ).symm

/-- At phase zero the angular kernel is the resolvent of the folded measure. -/
theorem phase_at_one (μ : Measure Circle) (u : ℝ) :
    (∫ w, poisson u 1 w ∂μ) =
      u * (∫ x : ℝ, 1 / (1 - x * (1 - u ^ 2)) ∂(μ.map fold)) := by
  have hm : Measurable fold := by unfold fold; fun_prop
  have hf : Measurable fun x : ℝ ↦ 1 / (1 - x * (1 - u ^ 2)) := by fun_prop
  rw [integral_map hm.aemeasurable hf.aestronglyMeasurable, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
  simp only [poisson, one_div w, fold, Circle.coe_inv_eq_conj, Complex.conj_re,
    ← mul_div_assoc, mul_one]

end Magnetization
