import Magnetization.Reference

/-! # Averaging the Poisson kernel over the phase circle -/

open MeasureTheory Real Set

noncomputable section
namespace Magnetization

/-- Send a Lee–Yang zero to the spectral variable `cos²(θ / 2)`. -/
def fold (z : Circle) : ℝ := (1 + (z : ℂ).re) / 2

/-- The law of a uniform phase on the unit circle. -/
def uniformPhase : Measure Circle :=
  ENNReal.ofReal (π⁻¹) • (volume.restrict (Ioc 0 π)).map (fun x : ℝ ↦ Circle.exp (2*x-π))

/-- The Poisson kernel with `u = tanh h`, centered on `w`. -/
def poisson (u : ℝ) (z w : Circle) : ℝ := u / (1 - fold (z / w) * (1 - u ^ 2))

instance : IsProbabilityMeasure uniformPhase where
  measure_univ := by
    rw [uniformPhase, smul_apply, Measure.map_apply (by fun_prop) MeasurableSet.univ,
      preimage_univ, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero, smul_eq_mul,
      ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ Real.pi_ne_zero, ENNReal.ofReal_one]

theorem uniformPhase_map : uniformPhase.map fold = reference := by
  have hm : Measurable fold := by unfold fold; fun_prop
  have he : fold ∘ (fun x : ℝ ↦ Circle.exp (2 * x - π)) = fun x ↦ sin x ^ 2 := by
    funext x
    rw [Function.comp_apply, fold, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
      cos_sub_pi, cos_two_mul_eq_one_sub]
    ring
  rw [uniformPhase, Measure.map_smul _ hm.aemeasurable, Measure.map_map hm (by fun_prop),
    he, reference]

theorem uniformPhase_integral {f : Circle → ℝ} (hf : Measurable f) :
    (∫ z, f z ∂uniformPhase) =
      π⁻¹ * ∫ x in (0 : ℝ)..π, f (Circle.exp (2 * x - π)) := by
  rw [uniformPhase, integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul,
    integral_map (by fun_prop) hf.aestronglyMeasurable,
    intervalIntegral.integral_of_le Real.pi_pos.le]

/-- Rotation amounts to shifting the angular integral by half the argument of the center. -/
theorem uniformPhase_rotate (w : Circle) {f : Circle → ℝ} (hf : Measurable f) :
    (∫ z, f (z / w) ∂uniformPhase) = ∫ z, f z ∂uniformPhase := by
  obtain ⟨a, rfl⟩ := Circle.exp_surjective w
  let g (x : ℝ) := f (Circle.exp (2 * x - π))
  have hg : Function.Periodic g π := by
    intro x
    dsimp [g]
    rw [show 2 * (x + π) - π = 2 * x - π + 2 * π by ring, Circle.exp_add_two_pi]
  have hs (x : ℝ) : f (Circle.exp (2 * x - π) / Circle.exp a) = g (x - a / 2) := by
    rw [← Circle.exp_sub, show 2 * x - π - a = 2 * (x - a / 2) - π by ring]
  have hm : Measurable (fun z : Circle ↦ f (z / Circle.exp a)) :=
    hf.comp (show Measurable (fun z : Circle ↦ z / Circle.exp a) by fun_prop)
  rw [uniformPhase_integral hm, uniformPhase_integral hf]
  simp only [hs]
  rw [intervalIntegral.integral_comp_sub_right g, show π - a / 2 = 0 - a / 2 + π by ring,
    hg.intervalIntegral_add_eq _ 0, zero_add]

/-- The Poisson kernels centered at arbitrary Lee–Yang zeros have unit mass. -/
theorem poisson_integral {u : ℝ} (hu : 0 < u) (hu1 : u < 1) (w : Circle) :
    (∫ z, poisson u z w ∂uniformPhase) = 1 := by
  let F (x : ℝ) := u / (1 - x * (1 - u ^ 2))
  have hf : Measurable F := by unfold F; fun_prop
  have hm : Measurable fold := by unfold fold; fun_prop
  change (∫ z, (F ∘ fold) (z / w) ∂uniformPhase) = 1
  rw [uniformPhase_rotate w (hf.comp hm)]
  have hr := reference_response hu hu1
  have hq : Measurable (fun x : ℝ ↦ 1 / (1 - x * (1 - u ^ 2))) := by fun_prop
  rw [← uniformPhase_map, integral_map hm.aemeasurable hq.aestronglyMeasurable,
    ← integral_const_mul] at hr
  simpa only [F, Function.comp_apply, ← mul_div_assoc, mul_one] using hr

end Magnetization
