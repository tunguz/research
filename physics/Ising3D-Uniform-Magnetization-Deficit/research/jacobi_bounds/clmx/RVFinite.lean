import RVFiniteGibbs
import RVBase
import RVFiniteSupport
import NonzeroQFT.FreeObservable
import NonzeroQFT.FreeState
import NonzeroQFT.MomentCutoff
import IsingI.Moments
import UniqueCFT.Field.Coupling.Magnetic

/-! Identify the compact tilt by a free-box limit at each fixed positive mesh.
Both probe and source involve only finitely many spins. Cylinder convergence
therefore applies separately to the numerator and denominator. -/

noncomputable section
namespace Ising3D
open Filter MeasureTheory QFTModel.Ising3D
open ConstructiveQFT.Model.Ising3D.ScalingLimit (DSS.sgn eventually_subset_box
  IsFreeBoundaryState.tendsto_boxObservable integrable_probeFieldLaw_of_continuous)
open scoped Topology

private def sample (a h : ℝ) (f : RealTest) (s : Finset Site)
    (σ : ↥s → Bool) : ℝ :=
  ∑ x : ↥s, (h * f (latticePoint a x.val)) * DSS.sgn (σ x)

/-- All supports contained in the finite cube have identical readings there
and on any extension of the finite spin configuration. -/
private theorem rv_sample_extend {a h : ℝ} {f : RealTest} {s t : Finset Site}
    {F : SpinConfiguration → ℝ}
    (hF : ∀ u : Finset Site, s ⊆ u → ∀ σ : SpinConfiguration,
      F σ = sample a h f u (fun i => σ i.val)) (hst : s ⊆ t) (σ : ↥t → Bool) :
    sample a h f s (fun i => σ ⟨i.val, hst i.property⟩) = sample a h f t σ := by
  let τ : SpinConfiguration := fun x => if hx : x ∈ t then σ ⟨x, hx⟩ else false
  have ht : (fun i : ↥t => τ i.val) = σ :=
    funext fun i => dite_eq_left i.property
  have hs : (fun i : ↥s => τ i.val) = fun i => σ ⟨i.val, hst i.property⟩ :=
    funext fun i => dite_eq_left (hst i.property)
  have he := (hF s (Finset.Subset.refl s) τ).symm.trans (hF t hst τ)
  rwa [ht, hs] at he

private theorem laplace_pos_mesh (ν : CriticalState) (p : NormalizationTest) {a : ℝ}
    (ha : 0 < a) (q : RealTest) :
    0 < UniqueCFT.fieldLaplace (normalizedFieldLaw ν p a) q := by
  have hc : Continuous (fun ω : TemperedField => Real.exp (ω q)) :=
    Real.continuous_exp.comp (continuous_eval_const q)
  exact integral_exp_pos (integrable_probeFieldLaw_of_continuous ν.val (IsingI.asProbe p) ha hc)

private theorem rv_cylinder (ν : CriticalState) (p : NormalizationTest) {a : ℝ}
    (ha : 0 < a) {f q : RealTest} (s : Finset Site)
    (hf : ∀ t : Finset Site, s ⊆ t → ∀ σ : SpinConfiguration,
      normalizedMagnetization ν p a σ f =
        sample a (a^3 / normalization ν p a) f t (fun i => σ i.val))
    (hq : ∀ t : Finset Site, s ⊆ t → ∀ σ : SpinConfiguration,
      normalizedMagnetization ν p a σ q =
        sample a (a^3 / normalization ν p a) q t (fun i => σ i.val))
    (G : ℝ → ℝ → ℝ) (hG : Continuous (fun ω : TemperedField => G (ω f) (ω q))) :
    Tendsto (fun N => boxExpectation N criticalBeta .free (fun σ =>
        G (sample a (a^3 / normalization ν p a) f (box N) σ)
          (sample a (a^3 / normalization ν p a) q (box N) σ))) atTop
      (𝓝 (∫ ω : TemperedField, G (ω f) (ω q) ∂(normalizedFieldLaw ν p a).toMeasure)) := by
  let h := a^3 / normalization ν p a
  let W := fun σ : ↥s → Bool => G (sample a h f s σ) (sample a h q s σ)
  have eq : (∫ ω : TemperedField, G (ω f) (ω q) ∂(normalizedFieldLaw ν p a).toMeasure) =
      ∫ σ, W (fun i => σ i.val) ∂ν.val.toMeasure := by
    rw [normalizedFieldLaw, ProbabilityMeasure.toMeasure_map, integral_map
      (UniqueCFT.Coupling.normalized_measurable ν p ha).aemeasurable
      hG.measurable.aestronglyMeasurable]
    apply integral_congr_ae
    exact Eventually.of_forall fun σ => congrArg₂ G
      (hf s (Finset.Subset.refl s) σ) (hq s (Finset.Subset.refl s) σ)
  rw [eq]
  have t := IsFreeBoundaryState.tendsto_boxObservable ν.property s W
  refine t.congr' ?_
  filter_upwards [eventually_subset_box s] with N hN
  change boxExpectation N criticalBeta .free _ = boxExpectation N criticalBeta .free _
  apply congrArg (boxExpectation N criticalBeta .free)
  funext σ
  rw [dite_eq_left hN]
  exact congrArg₂ G (rv_sample_extend hf hN σ) (rv_sample_extend hq hN σ)

/-- Exhausting free cubes at a fixed mesh with a compact external field
gives the tilted expectation under the normalized infinite-volume law. -/
theorem tendsto_rvMean (ν : CriticalState) (p : NormalizationTest) {a : ℝ}
    (ha : 0 < a) {f q : RealTest} (hf : HasCompactSupport ⇑f) (hq : HasCompactSupport ⇑q) :
    Tendsto (fun N => rvMean a (a^3 / normalization ν p a) f q N) atTop
      (𝓝 (tilted (normalizedFieldLaw ν p a) f q)) := by
  obtain ⟨s, hs⟩ := rv_local_sum ν p ha hf
  obtain ⟨t, ht⟩ := rv_local_sum ν p ha hq
  have both := rv_cylinder ν p ha (f := f) (q := q) (s ∪ t)
    (fun u hu => hs u (Finset.subset_union_left.trans hu))
    (fun u hu => ht u (Finset.subset_union_right.trans hu))
  have cq : Continuous (fun ω : TemperedField => Real.exp (ω q)) :=
    Real.continuous_exp.comp (continuous_eval_const q)
  have hn := both (fun x y => x * Real.exp y) ((continuous_eval_const f).mul cq)
  have hd := both (fun _ y => Real.exp y) cq
  refine (hn.div hd (laplace_pos_mesh ν p ha q).ne').congr fun N => ?_
  let h := a^3 / normalization ν p a
  exact (rv_gibbs N (fun x => h * f (latticePoint a x.val))
    (fun x => h * q (latticePoint a x.val))).symm

end Ising3D
#print axioms Ising3D.tendsto_rvMean
