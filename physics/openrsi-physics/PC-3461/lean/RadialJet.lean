import FieldData

/- The two derivatives of the joint action. Mixed derivatives commute,
so differentiating an angular translate of a radial tangent gives
exactly the radial derivative of the corresponding angular field. -/
open Set Filter Topology
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace PC3461.Field
open LensTorus PC3461.Action
variable {H : Type*} [TopologicalSpace H] [AddAction Torus H]

def mixed (c : Action.Chart H) (u n : T) (v : Plane) :=
  fderiv ℝ (fderiv ℝ (joint c)) (0,u) (0,n) (v,0)

namespace Data
variable (a : Data H) (p : H) {u : T} (hu : u ∈ (a.coord p).source)
include hu

theorem smooth_action : ContDiffAt ℝ ∞ (joint (a.coord p)) (0,u) :=
  a.smooth p p (0,u) hu (by
    change LensLattice.reduce 0 +ᵥ a.coord p u ∈ (a.coord p).target
    rw [map_zero,zero_vadd]
    exact (a.coord p).map_source hu)

theorem angular_D (v : Plane) :
    V (a.coord p) u v = fderiv ℝ (joint (a.coord p)) (0,u) (v,0) := by
  have m : HasFDerivAt (fun w : Plane => (w,u)) (ContinuousLinearMap.inl ℝ Plane T) 0 :=
    (hasFDerivAt_id _).prodMk (hasFDerivAt_const _ _)
  have h := (a.smooth_action p hu).differentiableAt (by simp)
  exact DFunLike.congr_fun (h.hasFDerivAt.comp (f:=fun w : Plane => (w,u)) 0 m).fderiv v

theorem field_smooth (v : Plane) : ContDiffAt ℝ ∞ (fun x => V (a.coord p) x v) u := by
  have h := (a.smooth_action p hu).fderiv_right (m:=∞) (by simp)
  have c := (h.comp (f:=fun x => ((0:Plane),x)) u (by fun_prop)).clm_apply
    (contDiffAt_const (c:=(v,(0:T))))
  exact c.congr_of_eventuallyEq (((a.coord p).open_source.eventually_mem hu).mono
    (fun _ hx => a.angular_D p hx v))

theorem move_zero_D (n : T) :
    fderiv ℝ (move (a.coord p) 0) u n=n := by
  have e : move (a.coord p) 0 =ᶠ[𝓝 u] id :=
    ((a.coord p).open_source.eventually_mem hu).mono (fun y hy => (a.action.chart p).move_zero y hy)
  rw [e.fderiv_eq,fderiv_id]
  rfl

theorem move_D (v : Plane) :
    HasDerivAt (fun t : ℝ => move (a.coord p) (flow v t) u) (V (a.coord p) u v) 0 := by
  have k : HasDerivAt (fun t : ℝ => (t • v,u)) (v,0) 0 := by
    simpa only [one_smul] using! (((hasDerivAt_id' (0:ℝ)).smul_const v).prodMk
      (hasDerivAt_const (0:ℝ) u))
  rw [a.angular_D p hu]
  exact ((a.smooth_action p hu).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq
    0 k (by simp)

theorem field_D (n : T) (v : Plane) {x : ℝ} (e : u=x • n) :
    HasDerivAt (fun y : ℝ => V (a.coord p) (y • n) v) (mixed (a.coord p) u n v) x := by
  have k : HasDerivAt (fun t : ℝ => ((0:Plane),t • n)) (0,n) x := by
    simpa only [one_smul] using! ((hasDerivAt_const x (0:Plane)).prodMk
      ((hasDerivAt_id' x).smul_const n))
  have h := ((a.smooth_action p hu).fderiv_right (m:=1) (by simp)).differentiableAt one_ne_zero
  have d := h.hasFDerivAt.comp_hasDerivAt_of_eq x k (by rw [e])
  have b := d.clm_apply (hasDerivAt_const x (v,(0:T)))
  simp only [map_zero,add_zero] at b
  apply b.congr_of_eventuallyEq
  have z : ContinuousAt (fun y : ℝ => y • n) x := by fun_prop
  filter_upwards [z.eventually ((a.coord p).open_source.eventually_mem (by rwa [e] at hu))]
    with y hy
  exact a.angular_D p hy v

variable [ContinuousVAdd Torus H]

theorem move_hits (v : Plane) :
    ∀ᶠ t in 𝓝 (0:ℝ), flow v t +ᵥ a.coord p u ∈ (a.coord p).target := by
  have c := (flow_cont v).vadd (continuous_const (y:=a.coord p u))
  apply c.continuousAt.eventually ((a.coord p).open_target.eventually_mem _)
  change flow v 0 +ᵥ a.coord p u ∈ _
  rw [flow_zero,zero_vadd]
  exact (a.coord p).map_source hu

theorem move_mixed (n : T) (v : Plane) : HasDerivAt
    (fun t : ℝ => fderiv ℝ (move (a.coord p) (flow v t)) u n)
    (mixed (a.coord p) u n v) 0 := by
  have k : HasDerivAt (fun t : ℝ => (t • v,u)) (v,0) 0 := by
    simpa only [one_smul] using! (((hasDerivAt_id' (0:ℝ)).smul_const v).prodMk
      (hasDerivAt_const (0:ℝ) u))
  have z := a.smooth_action p hu
  have h := (z.fderiv_right (m:=1) (by simp)).differentiableAt one_ne_zero
  have d := h.hasFDerivAt.comp_hasDerivAt_of_eq 0 k (by simp)
  have b := d.clm_apply (hasDerivAt_const (0:ℝ) ((0:Plane),n))
  simp only [map_zero,add_zero] at b
  rw [mixed,z.isSymmSndFDerivAt (by simp) (0,n) (v,0)]
  apply b.congr_of_eventuallyEq
  filter_upwards [a.move_hits p hu v] with t ht
  have i : HasFDerivAt (fun y : T => (t • v,y)) (ContinuousLinearMap.inr ℝ Plane T) u :=
    (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
  have m : ContDiffAt ℝ ∞ (joint (a.coord p)) (t • v,u) := a.smooth p p (t • v,u) hu ht
  exact DFunLike.congr_fun (((m.differentiableAt (by simp)).hasFDerivAt.comp
    (f:=fun y : T => (t • v,y)) u i).fderiv) n

#print axioms angular_D
#print axioms field_D
#print axioms move_mixed
end Data
end PC3461.Field
end
