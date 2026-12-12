import IntrinsicRegularity

/- The Gaussian null potential inherits smoothness from the tensor
equation in the original centered atlas, also at the axes. -/
open Set Matrix Filter Topology
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1650000
noncomputable section
namespace PC3461.Intrinsic.Vacuum
open PC3461.Field PC3461.Action LensTorus Section
variable {H : Type*} [TopologicalSpace H] [AddAction Torus H]
    {A : MetricAtlas H} {Λ : ℝ} {F : H → ℝ}

theorem chart_smooth (h : Vacuum A Λ F) (p : H) {u : T} (hu : u ∈ (A.coord p).source) :
    ContDiffAt ℝ ∞ (F ∘ A.coord p) u := by
  let B : Domain ≃L[ℝ] T := ContinuousLinearEquiv.ofFinrankEq (by
    simp [Domain,Plane,T,Module.finrank_prod,Complex.finrank_real_complex])
  let x := B.symm u
  have bx : B x=u := B.apply_symm_apply u
  have src : B x ∈ (A.coord p).source := bx.symm ▸ hu
  have rank (y : Domain) : Function.Bijective (fderiv ℝ B y) := by
    rw [B.hasFDerivAt.fderiv]
    exact B.bijective
  have s : ContDiffAt ℝ ∞ (F ∘ A.coord p ∘ B) x := by
    let c := pull (A.g p) (A.h p) B
    have g (i j : Idx) : ContDiffAt ℝ ∞ (fun y => c.g y i j) x := by
      simp only [c,pull,of_apply,B.hasFDerivAt.fderiv]
      exact (((A.smooth_g p _ src).comp x B.contDiff.contDiffAt).clm_apply
        contDiffAt_const).clm_apply contDiffAt_const
    have w (i : Idx) : ContDiffAt ℝ ∞ (fun y => c.h y i) x := by
      simp only [c,pull,B.hasFDerivAt.fderiv]
      exact ((A.smooth_h p _ src).comp x B.contDiff.contDiffAt).clm_apply contDiffAt_const
    apply (Components.smooth_coefficient (c:=c) Λ g w (invertible src (rank x))).congr_of_eventuallyEq
    filter_upwards [B.continuous.continuousAt.eventually
      ((A.coord p).open_source.eventually_mem src)] with y hy
    exact (h p y B hy B.contDiff.contDiffAt (rank y)).2
  simpa only [Function.comp_assoc,ContinuousLinearEquiv.self_comp_symm,Function.comp_id] using
    s.comp (f:=B.symm) u B.symm.contDiff.contDiffAt

theorem continuous (h : Vacuum A Λ F) : Continuous F := by
  refine continuous_iff_continuousAt.mpr fun p => ?_
  have hp : p ∈ (A.coord p).target := by
    simpa only [A.point] using (A.coord p).map_source (A.at_zero p)
  have m : ContinuousAt (F ∘ A.coord p) ((A.coord p).symm p) :=
    (h.chart_smooth p ((A.coord p).map_target hp)).continuousAt
  apply (m.comp ((A.coord p).symm.continuousAt hp)).congr_of_eventuallyEq
  filter_upwards [(A.coord p).open_target.eventually_mem hp] with q hq
  simp only [Function.comp_apply,(A.coord p).right_inv hq]

#print axioms chart_smooth
#print axioms continuous
end PC3461.Intrinsic.Vacuum
end
