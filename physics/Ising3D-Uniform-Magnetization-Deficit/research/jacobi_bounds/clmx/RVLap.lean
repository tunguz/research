import RVBase
import UniqueCFT.Limit.Unit
import NonzeroQFT.MomentTruncation
import NonzeroQFT.MomentCutoff
import IsingI.Moments

/-! Weak convergence of the tilted first moment. The square of the
observable is dominated by a pair of Laplace tests at signed sources. -/

noncomputable section
namespace Ising3D

open Filter MeasureTheory UniqueCFT
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit (integrable_probeFieldLaw_of_continuous)
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
  {f q : RealTest}

private theorem tilted_sq_real (x y : ℝ) :
    (x * Real.exp y)^2 ≤ Real.exp (2 * (y+x)) + Real.exp (2 * (y-x)) := by
  have bound (t : ℝ) (ht : 0 ≤ t) : (t * Real.exp y)^2 ≤ Real.exp (2 * (y+t)) := by
    rw [two_mul, Real.exp_add, Real.exp_add, ← sq]
    apply pow_le_pow_left₀ (mul_nonneg ht (Real.exp_pos _).le)
    rw [mul_comm t]
    exact mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right zero_le_one).trans
      (Real.add_one_le_exp t)) (Real.exp_pos _).le
  rcases le_total 0 x with h|h
  · exact (bound x h).trans (le_add_of_nonneg_right (Real.exp_pos _).le)
  · have hn := bound (-x) (neg_nonneg.mpr h)
    rw [neg_mul, neg_sq, ← sub_eq_add_neg] at hn
    exact hn.trans (le_add_of_nonneg_left (Real.exp_pos _).le)

private theorem tilted_sq_bound (ρ : FieldLaw)
    (hi : ∀ g : RealTest, HasCompactSupport ⇑g →
      Integrable (fun ω : TemperedField => Real.exp (ω g)) ρ.toMeasure)
    (hf : HasCompactSupport ⇑f) (hq : HasCompactSupport ⇑q) :
    Integrable (fun ω : TemperedField => (ω f * Real.exp (ω q)) ^ 2) ρ.toMeasure ∧
      (∫ ω : TemperedField, (ω f * Real.exp (ω q)) ^ 2 ∂ρ.toMeasure) ≤
        fieldLaplace ρ ((2 : ℝ) • (q+f)) + fieldLaplace ρ ((2 : ℝ) • (q-f)) := by
  have hplus := hi ((2 : ℝ) • (q+f)) ((hq.add hf).smul_left (f := fun _ => (2 : ℝ)))
  have hminus := hi ((2 : ℝ) • (q-f)) ((hq.sub hf).smul_left (f := fun _ => (2 : ℝ)))
  have hb (ω : TemperedField) : (ω f * Real.exp (ω q)) ^ 2 ≤
      Real.exp (ω ((2 : ℝ) • (q+f))) + Real.exp (ω ((2 : ℝ) • (q-f))) := by
    simp only [map_smul, map_add, map_sub, smul_eq_mul]
    exact tilted_sq_real _ _
  have hc : Continuous (fun ω : TemperedField => (ω f * Real.exp (ω q))^2) :=
    ((continuous_eval_const f).mul (Real.continuous_exp.comp (continuous_eval_const q))).pow 2
  have hint := (hplus.add hminus).mono' hc.measurable.aestronglyMeasurable
    (Eventually.of_forall fun ω => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hb ω)
  refine ⟨hint, ?_⟩
  rw [fieldLaplace, fieldLaplace, ← integral_add hplus hminus]
  exact integral_mono hint (hplus.add hminus) hb

private theorem compact_exp (hμ : IsSubsequentialScalingLimit ν p a μ)
    (g : RealTest) (hg : HasCompactSupport ⇑g) :
    Integrable (fun ω : TemperedField => Real.exp (ω g)) μ.toMeasure := by
  have hc : Continuous (fun ω : TemperedField => Real.exp (ω g)) :=
    Real.continuous_exp.comp (continuous_eval_const g)
  exact (integrable_exp_abs_test hμ hg).mono' hc.measurable.aestronglyMeasurable
    (Eventually.of_forall fun ω => by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.mpr (le_abs_self _))

theorem tilted_numerator_limit (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hf : HasCompactSupport ⇑f) (hq : HasCompactSupport ⇑q) :
    Tendsto (fun j => ∫ ω : TemperedField, ω f * Real.exp (ω q)
      ∂(normalizedFieldLaw ν p (a j)).toMeasure) atTop
      (𝓝 (∫ ω : TemperedField, ω f * Real.exp (ω q) ∂μ.toMeasure)) := by
  have hp := tendsto_fieldLaplace hμ (f := (2 : ℝ) • (q+f))
    ((hq.add hf).smul_left (f := fun _ => (2 : ℝ)))
  have hn := tendsto_fieldLaplace hμ (f := (2 : ℝ) • (q-f))
    ((hq.sub hf).smul_left (f := fun _ => (2 : ℝ)))
  obtain ⟨C,hC⟩ := (hp.add hn).bddAbove_range
  have hb := tilted_sq_bound μ (compact_exp hμ) hf hq
  have hc : Continuous (fun ω : TemperedField => ω f * Real.exp (ω q)) :=
    (continuous_eval_const f).mul (Real.continuous_exp.comp (continuous_eval_const q))
  refine NonzeroQFT.tendsto_integral_of_sq_bounds (C := C) hμ.2 hc
    ⟨hb.1, hb.2.trans (le_of_tendsto (hp.add hn)
      (Eventually.of_forall fun j => hC (Set.mem_range_self j)))⟩ ?_
  intro j
  have hint (g : RealTest) (_ : HasCompactSupport ⇑g) :
      Integrable (fun ω : TemperedField => Real.exp (ω g))
        (normalizedFieldLaw ν p (a j)).toMeasure :=
    integrable_probeFieldLaw_of_continuous ν.val (IsingI.asProbe p)
      (hμ.1.1 j) (Real.continuous_exp.comp (continuous_eval_const g))
  have h := tilted_sq_bound _ hint hf hq
  exact ⟨h.1, h.2.trans (hC (Set.mem_range_self j))⟩

/-- A compactly supported source tilts the normalized lattice fields
continuously through all positive meshes approaching zero. -/
theorem tendsto_tilted (hl : IsFullScalingLimit ν p μ)
    (hf : HasCompactSupport ⇑f) (hq : HasCompactSupport ⇑q) :
    Tendsto (fun a : ℝ => tilted (normalizedFieldLaw ν p a) f q)
      (𝓝[>] 0) (𝓝 (tilted μ f q)) := by
  refine tendsto_of_vanishing_mesh fun a ha => ?_
  have hμ := hl.isSubsequentialScalingLimit ha
  have hp : 0 < fieldLaplace μ q := integral_exp_pos (compact_exp hμ q hq)
  exact (tilted_numerator_limit hμ hf hq).div (tendsto_fieldLaplace hμ hq) hp.ne'

end Ising3D

#print axioms Ising3D.tendsto_tilted
