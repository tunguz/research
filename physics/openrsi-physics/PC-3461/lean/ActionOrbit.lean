import ActionFaithful

/- The differential of the orbit map detects exactly the one-parameter
subgroups in the stabilizer. We use only the local C¹ action and its
group law, without assuming a Lie subgroup or an orbit theorem. -/
open Set Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 1250000
noncomputable section
namespace PC3461.Action
open LensTorus
variable {H : Type*} [TopologicalSpace H] [AddAction Torus H] {p : H}

namespace Normal
variable (a : Normal p)

theorem dball (w : Plane) (ht : LensLattice.reduce w +ᵥ p=p) :
    R a.chart (LensLattice.reduce w) =
      (fderiv ℝ (joint a.chart) (w,0)).comp (ContinuousLinearMap.inr ℝ Plane T) := by
  have h := (a.smooth w 0 a.at_zero (by rw [a.center,ht]; exact a.here)).differentiableAt
    one_ne_zero
  have k : HasFDerivAt (fun z : T => (w,z)) (ContinuousLinearMap.inr ℝ Plane T) 0 :=
    (hasFDerivAt_const w _).prodMk (hasFDerivAt_id _)
  exact (h.hasFDerivAt.comp 0 k).fderiv

theorem dejoint (w : Plane) (z : T) :
    fderiv ℝ (joint a.chart) 0 (w,z) = velocity a.chart w+z := by
  have h := a.smooth_zero.differentiableAt one_ne_zero
  have k := (ContinuousLinearMap.inl ℝ Plane T).hasFDerivAt (x:=0)
  have e : velocity a.chart = (fderiv ℝ (joint a.chart) 0).comp
      (ContinuousLinearMap.inl ℝ Plane T) := (h.hasFDerivAt.comp (f:=ContinuousLinearMap.inl ℝ Plane T) 0 k).fderiv
  have j := a.dball 0 (by rw [map_zero,zero_vadd])
  rw [map_zero] at j
  have i : fderiv ℝ (joint a.chart) 0 (0,z) = z := by
    simpa using! (DFunLike.congr_fun j z).symm.trans (a.R_zero z)
  rw [show (w,z)=(w,0)+(0,z) by simp,map_add,i,e]
  rfl

theorem flow_continuous {v : Plane} (h : ∀ t : ℝ, flow v t +ᵥ p=p) :
    Continuous (fun t : ℝ => R a.chart (flow v t)) := by
  have c : Continuous (fun t : ℝ => fderiv ℝ (joint a.chart) (t • v,0)) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    have e := a.smooth (t • v) 0 a.at_zero
      (by rw [a.center,show LensLattice.reduce (t • v) +ᵥ p = p from h t]; exact a.here)
    exact (e.continuousAt_fderiv one_ne_zero).comp (f:=fun s : ℝ => (s • v,0)) (by fun_prop)
  exact (c.clm_comp (continuous_const (y:=ContinuousLinearMap.inr ℝ Plane T))).congr
    (fun t => (a.dball (t • v) (h t)).symm)

theorem dshift (v : Plane) (t : ℝ) :
    HasDerivAt (fun z : ℝ => a.chart.symm (flow v (z-t) +ᵥ p)) (velocity a.chart v) t := by
  have d := a.dorbit.comp_hasDerivAt_of_eq t (((hasDerivAt_id' t).sub_const t).smul_const v)
    (by simp)
  simpa [Function.comp_def,orbit,joint,move,a.center,flow] using d

variable [ContinuousVAdd Torus H]
theorem local_kernel {v : Plane} (hv : velocity a.chart v=0) :
    ∀ᶠ t in 𝓝 (0:ℝ), flow v t +ᵥ p=p := by
  let F (t : ℝ) := a.chart.symm (flow v t +ᵥ p)
  have c := (flow_cont v).vadd (continuous_const (y:=p))
  have e : ∀ᶠ t in 𝓝 (0:ℝ), flow v t +ᵥ p ∈ a.chart.target :=
    c.continuousAt.eventually (a.chart.open_target.eventually_mem (by
      change flow v 0 +ᵥ p ∈ _
      rw [flow_zero,zero_vadd]
      exact a.here))
  have d (t : ℝ) (ht : flow v t +ᵥ p ∈ a.chart.target) : HasDerivAt F 0 t := by
    have d₁ := a.dshift v t
    rw [hv] at d₁
    have d₂ := (a.derivative a.at_zero (t:=flow v t) (by rwa [a.center])).differentiableAt
      one_ne_zero
    have i := d₂.hasFDerivAt.comp_hasDerivAt_of_eq t d₁ (by simp [a.zero])
    rw [map_zero] at i
    apply i.congr_of_eventuallyEq
    have r : Tendsto (fun z : ℝ => z-t) (𝓝 t) (𝓝 0) := by
      simpa using! (continuous_id.sub (continuous_const (y:=t))).continuousAt (x:=t) |>.tendsto
    filter_upwards [r.eventually e] with z hz
    change a.chart.symm (flow v z +ᵥ p) = move _ _ (a.chart.symm (flow v (z-t) +ᵥ p))
    rw [move,a.chart.right_inv hz,← add_vadd,← flow_add,add_sub_cancel]
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp e
  have m (t : ℝ) (ht : t ∈ Metric.ball (0:ℝ) r) : F t = F 0 :=
    Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0:ℝ) r).isPreconnected
      (f:=F) (fun z hz => (d z (hr' hz)).differentiableAt.differentiableWithinAt)
      (fun z hz => (d z (hr' hz)).deriv) ht (Metric.mem_ball_self hr)
  filter_upwards [Metric.ball_mem_nhds (0:ℝ) hr] with t ht
  have y := m t ht
  simp only [F,flow_zero,zero_vadd,a.zero] at y
  exact (a.chart.right_inv (hr' ht)).symm.trans ((congrArg a.chart y).trans a.center)

theorem kernel [T2Space H] {v : Plane} :
    velocity a.chart v=0 ↔ ∀ t : ℝ, flow v t +ᵥ p=p := by
  constructor
  · intro hv
    let S := {t : ℝ | flow v t +ᵥ p=p}
    have hc : IsClosed S := isClosed_eq ((flow_cont v).vadd continuous_const) continuous_const
    have ho : IsOpen S := by
      apply isOpen_iff_mem_nhds.mpr
      intro t ht
      have u : Tendsto (fun z : ℝ => z-t) (𝓝 t) (𝓝 0) := by
        simpa using! (continuous_id.sub (continuous_const (y:=t))).continuousAt (x:=t) |>.tendsto
      filter_upwards [u.eventually (a.local_kernel hv)] with z hz
      change flow v z +ᵥ p=p
      rw [show z=t+(z-t) by ring,flow_add,add_vadd,hz]
      exact ht
    have j := (show IsClopen S from ⟨hc,ho⟩).eq_univ
      ⟨0,show flow v 0 +ᵥ p=p by simp⟩
    intro t
    show t ∈ S
    rw [j]
    trivial
  intro h
  have e := a.dshift v 0
  simp only [h] at e
  exact e.unique (hasDerivAt_const _ _)

end Normal

theorem Geometry.has_velocity [ContinuousVAdd Torus H] [T2Space H] [PreconnectedSpace H]
    (g : Geometry H) (a : Normal p) : ∃ v : Plane, velocity a.chart v ≠ 0 := by
  by_contra! h
  obtain ⟨t,ht⟩ := g.free_of_fixed p
  obtain ⟨v,rfl⟩ := LensLattice.surjective t
  apply ht
  simpa [flow] using a.kernel.mp (h v) 1

#print axioms Normal.dejoint
#print axioms Normal.flow_continuous
#print axioms Normal.kernel
#print axioms Geometry.has_velocity
end PC3461.Action
end
