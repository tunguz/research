import SourcePairData

/- Evaluating the two tensor equations in a common chart recovers the
potential under any pair isometry. In particular no invariance of the
potential under the original torus needs to be assumed here. -/
open Set Filter Topology
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace PC3461.Original
open PC3461.Field PC3461.Action LensTorus Intrinsic
variable {H J : Type*} [TopologicalSpace H] [AddAction Torus H]
    [TopologicalSpace J] [AddAction Torus J]
    {A : MetricAtlas H} {A' : MetricAtlas J} {φ : H ≃ₜ J}
    {F : H → ℝ} {F' : J → ℝ} {Λ : ℝ}

theorem HorizonIso.carries (h : HorizonIso A A' φ) (eq : Vacuum A Λ F)
    (eq' : Vacuum A' Λ F') (p : H) : F' (φ p) = F p := by
  let q := φ p
  have ht : φ (A.coord p 0) ∈ (A'.coord q).target := by
    rw [A.point]
    simpa only [A'.point] using (A'.coord q).map_source (A'.at_zero q)
  obtain ⟨f,cf,hf,e⟩ := spatial_chart (A':=A') (A.at_zero p) ht
  have s := (h p q 0 (A.at_zero p) f cf hf e).1
  let B : Domain ≃L[ℝ] T := ContinuousLinearEquiv.ofFinrankEq (by
    simp [Domain,Plane,T,Module.finrank_prod,Complex.finrank_real_complex])
  have b : Function.Bijective (fderiv ℝ B 0) := by
    rw [B.hasFDerivAt.fderiv]
    exact B.bijective
  have b₀ : B 0 ∈ (A.coord p).source := by rw [map_zero]; exact A.at_zero p
  have t : (f ∘ B) 0 ∈ (A'.coord q).source := by simpa using hf
  have r : Function.Bijective (fderiv ℝ (f ∘ B) 0) := by
    rw [fderiv_comp _ (by rw [map_zero]; exact s.differentiableAt (by simp))
      B.differentiableAt,map_zero]
    exact (h.rank (A.at_zero p) cf hf e).comp b
  have u := (eq p 0 B b₀ B.contDiff.contDiffAt b).2
  have v := (eq' q 0 (f ∘ B) t ((show ContDiffAt ℝ ∞ f (B 0) by rwa [map_zero]).comp 0
    B.contDiff.contDiffAt) r).2
  rw [map_zero,A.point] at u
  rw [Function.comp_apply,map_zero,e.self_of_nhds,A.point] at v
  rw [v,u]
  let c := pull (A'.g q) (A'.h q) (f ∘ B)
  let d := pull (A.g p) (A.h p) B
  have y₀ : Tendsto B (𝓝 0) (𝓝 0) := by simpa using B.continuous.tendsto 0
  have j : ∀ᶠ y in 𝓝 (0:Domain), c.g y=d.g y ∧ c.h y=d.h y := by
    filter_upwards [y₀.eventually ((A.coord p).open_source.eventually_mem (A.at_zero p)),
      y₀.eventually (cf.eventually ((A'.coord q).open_source.eventually_mem hf)),
      y₀.eventually (eventually_eventually_nhds.mpr e),
      y₀.eventually ((s.of_le (m:=1) (by simp)).eventually (by simp))]
      with y hy hy' iy sy
    have a := h p q _ hy f sy.continuousAt hy' iy
    have k := fderiv_comp y (sy.differentiableAt one_ne_zero) B.differentiableAt
    constructor
    · ext i l
      simp only [c,d,pull,Matrix.of_apply,Function.comp_apply,k,ContinuousLinearMap.comp_apply]
      exact (a.2.1 _ _).symm
    funext i
    simp only [c,d,pull,Function.comp_apply,k,ContinuousLinearMap.comp_apply]
    exact (a.2.2 _).symm
  exact Components.coefficient_congr (c:=c) (d:=d) (j.mono fun _ l => l.1)
    (j.mono fun _ l => l.2) Λ

#print axioms HorizonIso.carries
end PC3461.Original
end
