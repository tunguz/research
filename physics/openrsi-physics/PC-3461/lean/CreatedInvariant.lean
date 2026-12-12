import CreatedScalar

/- The coefficient determined by (γ,h) inherits their smoothness
and invariance without invoking the field equation. -/
open Set Filter Topology
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 500000
noncomputable section
namespace PC3461.Intrinsic
open PC3461.Field PC3461.Action Geodesic LensTorus Section
attribute [local instance] iD iD' iM iM' iT iT'

variable {H : Type*} [TopologicalSpace H] [AddAction Torus H]
    (A : MetricAtlas H) (Λ : ℝ)

theorem scalar_smooth (p : H) {u : T} (hu : u ∈ (A.coord p).source) :
    ContDiffAt ℝ ∞ (scalar A Λ ∘ A.coord p) u := by
  let x := standard.symm u
  have bx : standard x=u := standard.apply_symm_apply u
  have src : standard x ∈ (A.coord p).source := bx.symm ▸ hu
  have rank (y : Domain) : Function.Bijective (fderiv ℝ standard y) := by
    rw [standard.hasFDerivAt.fderiv]
    exact standard.bijective
  have s : ContDiffAt ℝ ∞ (scalar A Λ ∘ A.coord p ∘ standard) x := by
    let c := pull (A.g p) (A.h p) standard
    have g (i j : Idx) : ContDiffAt ℝ ∞ (fun y => c.g y i j) x := by
      simp only [c,pull,Matrix.of_apply,standard.hasFDerivAt.fderiv]
      exact (((A.smooth_g p _ src).comp x standard.contDiff.contDiffAt).clm_apply
        contDiffAt_const).clm_apply contDiffAt_const
    have w (i : Idx) : ContDiffAt ℝ ∞ (fun y => c.h y i) x := by
      simp only [c,pull,standard.hasFDerivAt.fderiv]
      exact ((A.smooth_h p _ src).comp x standard.contDiff.contDiffAt).clm_apply contDiffAt_const
    apply (Components.smooth_coefficient (c:=c) Λ g w (invertible src (rank x))).congr_of_eventuallyEq
    filter_upwards [standard.continuous.continuousAt.eventually
      ((A.coord p).open_source.eventually_mem src)] with y hy
    exact scalar_formula hy standard.contDiff.contDiffAt (rank y) Λ
  simpa only [Function.comp_assoc,ContinuousLinearEquiv.self_comp_symm,Function.comp_id] using
    s.comp (f:=standard.symm) u standard.symm.contDiff.contDiffAt

variable [ContinuousVAdd Torus H]

theorem scalar_invariant (t : Torus) (p : H) :
    scalar A Λ (t +ᵥ p) = scalar A Λ p := by
  let q := t +ᵥ p
  let f := transition (A.coord p) (A.coord q) t
  have l : t +ᵥ A.coord p 0 ∈ (A.coord q).target := by
    rw [A.point]
    simpa only [A.point] using (A.coord q).map_source (A.at_zero q)
  have h : ContDiffAt ℝ ∞ f 0 := by
    obtain ⟨w,rfl⟩ := LensLattice.surjective t
    exact (A.smooth p q (w,0) (A.at_zero p) l).comp (f:=fun z => (w,z)) 0
      (contDiffAt_const.prodMk contDiffAt_id)
  have rank : Function.Bijective (fderiv ℝ f 0) := by
    have inj : Function.Injective (fderiv ℝ f 0) := by
      apply (injective_iff_map_eq_zero _).mpr
      intro v hv
      by_contra ne
      have d := A.positive p _ (A.at_zero p) _ ne
      rw [← (A.invariant p q t _ (A.at_zero p) l).1,show
        fderiv ℝ (transition (A.coord p) (A.coord q) t) 0 v=0 from hv] at d
      simp at d
    exact ⟨inj,LinearMap.surjective_of_injective (f:=(fderiv ℝ f 0).toLinearMap) inj⟩
  have j : Function.Bijective (fderiv ℝ (f ∘ standard) 0) := by
    rw [fderiv_comp _ (by rw [map_zero]; exact h.differentiableAt (by simp))
      standard.differentiableAt,map_zero]
    exact rank.comp standard_rank
  have u : (f ∘ standard) 0 ∈ (A.coord q).source := by
    rw [Function.comp_apply,map_zero]
    exact (A.coord q).map_target l
  have e := scalar_formula u ((show ContDiffAt ℝ ∞ f (standard 0) by rwa [map_zero]).comp 0
    standard.contDiff.contDiffAt) j Λ
  have id₀ : A.coord q ((f ∘ standard) 0) = t +ᵥ p := by
    rw [Function.comp_apply,map_zero,show A.coord q (f 0) = _ from (A.coord q).right_inv l,
      A.point]
  rw [id₀] at e
  refine e.trans ?_
  let c := pull (A.g q) (A.h q) (f ∘ standard)
  let c' := pull (A.g p) (A.h p) standard
  have d : ∀ᶠ y in 𝓝 (0:Domain), c.g y=c'.g y ∧ c.h y=c'.h y := by
    have y₀ : Tendsto standard (𝓝 0) (𝓝 0) := by simpa using standard.continuous.tendsto 0
    have ct : ContinuousAt (fun z => t +ᵥ A.coord p z) 0 :=
      continuousAt_const.vadd ((A.coord p).continuousAt (A.at_zero p))
    filter_upwards [y₀.eventually ((A.coord p).open_source.eventually_mem (A.at_zero p)),
      y₀.eventually (ct.eventually ((A.coord q).open_target.eventually_mem l)),
      y₀.eventually ((h.of_le (m:=1) (by simp)).eventually (by simp))] with y uy ly hy
    have o := A.invariant p q t _ uy ly
    have z := fderiv_comp y (hy.differentiableAt one_ne_zero) standard.differentiableAt
    constructor
    · ext i m
      simp only [c,c',pull,Matrix.of_apply,Function.comp_apply,z,ContinuousLinearMap.comp_apply]
      exact o.1 _ _
    funext i
    simp only [c,c',pull,Function.comp_apply,z,ContinuousLinearMap.comp_apply]
    exact o.2 _
  exact Components.coefficient_congr (c:=c) (d:=c')
    (d.mono fun _ i => i.1) (d.mono fun _ i => i.2) Λ

theorem Vacuum.invariant {A : MetricAtlas H} {Λ : ℝ} {F : H → ℝ} (h : Vacuum A Λ F)
    (t : Torus) (p : H) : F (t +ᵥ p)=F p := by
  rw [h.unique,scalar_invariant]

#print axioms scalar_smooth
#print axioms scalar_invariant
#print axioms Vacuum.invariant
end PC3461.Intrinsic
end
