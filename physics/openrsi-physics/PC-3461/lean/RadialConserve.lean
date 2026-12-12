import RadialJet

/- Pairing the radial tangent with any fundamental vector field is
constant on a straight ray in normal coordinates. We differentiate
the Gauss identity and angular invariance, then use the mean value
theorem on the signed ray. -/
open Set Filter Topology
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace PC3461.Field
open LensTorus PC3461.Action
variable {H : Type*} [TopologicalSpace H] [AddAction Torus H]

namespace Data
variable (a : Data H) (p : H) (n : T) {x : ℝ} (hx : x • n ∈ (a.coord p).source)
include hx

theorem radial_dot (v : T) : a.g p (x • n) n v = dot n v := by
  by_cases h : x=0
  · rw [h,zero_smul,a.center]
  have e := a.gauss p _ hx v
  rw [map_smul,smul_apply,smul_eq_mul,dot_smul'] at e
  exact mul_left_cancel₀ h e

theorem unit_speed (e : dot n n=1) : a.g p (x • n) n n = 1 :=
  (a.radial_dot p n hx n).trans e

theorem gauss_D (nx : x≠0) (v : T) :
    fderiv ℝ (a.g p) (x • n) v n n=0 := by
  let f (t : ℝ) := x • n + t • v
  have z : f 0=x • n := by simp [f]
  have b : HasDerivAt f v 0 := by
    simpa only [one_smul] using! (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add (x • n))
  have d := ((a.smooth_g p _ hx).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq
    0 b z.symm
  have e := (d.clm_apply b).clm_apply (hasDerivAt_const (0:ℝ) n)
  have i := (a.g p 0 n).hasFDerivAt.comp_hasDerivAt 0 b
  have eq : (fun t => a.g p (f t) (f t) n) =ᶠ[𝓝 0] (fun t => a.g p 0 n (f t)) := by
    filter_upwards [b.continuousAt.eventually ((a.coord p).open_source.eventually_mem
      (show f 0 ∈ _ by rwa [z]))] with t ht
    rw [a.gauss _ _ ht,a.center,dot_comm]
  have m := e.unique (i.congr_of_eventuallyEq eq)
  simp only [Function.comp_apply,z,map_zero,add_zero,add_apply,
    map_smul,smul_apply,smul_eq_mul,a.center] at m
  rw [a.sym _ _ hx v n,a.radial_dot p n hx] at m
  apply (mul_eq_zero.mp (show x * fderiv ℝ (a.g p) (x • n) v n n=0 by linarith)).resolve_left nx

variable [ContinuousVAdd Torus H]

theorem killing (v : Plane) :
    fderiv ℝ (a.g p) (x • n) (V (a.coord p) (x • n) v) n n +
    2*a.g p (x • n) n (mixed (a.coord p) (x • n) n v) = 0 := by
  have b := a.move_D p hx v
  have z : move (a.coord p) (flow v 0) (x • n) = x • n := by
    rw [flow_zero]
    exact (a.action.chart p).move_zero _ hx
  have d := ((a.smooth_g p _ hx).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq
    0 b z.symm
  have u := a.move_mixed p hx n v
  have e := (d.clm_apply u).clm_apply u
  have m := e.unique ((hasDerivAt_const (0:ℝ) (a.g p (x • n) n n)).congr_of_eventuallyEq
    (by
      filter_upwards [a.move_hits p hx v] with t ht
      exact (a.invariant p p _ _ hx ht).1 n n))
  rw [flow_zero] at z
  simp only [Function.comp_apply,z,flow_zero,a.move_zero_D p hx,
    add_apply] at m
  rw [a.sym _ _ hx (mixed _ _ _ _) n] at m
  linarith

theorem radial_D (v : Plane) (nx : x≠0) :
    HasDerivAt (fun y : ℝ => a.g p 0 n (V (a.coord p) (y • n) v)) 0 x := by
  have d := (a.g p 0 n).hasFDerivAt.comp_hasDerivAt x (a.field_D p hx n v rfl)
  apply d.congr_deriv
  have e := a.killing p n hx v
  rw [a.gauss_D p n hx nx,a.radial_dot p n hx] at e
  rw [a.center]
  linarith

end Data

theorem conserve [ContinuousVAdd Torus H] (a : Data H) (p : H) (n : T) {x : ℝ}
    (hx : ∀ t ∈ uIcc 0 x, t • n ∈ (a.coord p).source) (v : Plane) :
    a.g p (x • n) n (V (a.coord p) (x • n) v) = dot n (velocity (a.coord p) v) := by
  let F (t : ℝ) := a.g p 0 n (V (a.coord p) (t • n) v)
  have c : ContinuousOn F (uIcc 0 x) := by
    intro y hy
    exact ((a.g p 0 n).hasFDerivAt.comp_hasDerivAt y
      (a.field_D p (hx y hy) n v rfl)).continuousAt.continuousWithinAt
  have e : F x=F 0 := by
    rcases lt_trichotomy 0 x with u|u|u
    · rw [uIcc_of_le u.le] at c hx
      obtain ⟨_,_,d⟩ := exists_hasDerivAt_eq_slope F (fun _ => (0:ℝ)) u c
        (fun t ht => a.radial_D p n (hx t (Ioo_subset_Icc_self ht)) v ht.1.ne')
      exact sub_eq_zero.mp (((eq_div_iff (sub_ne_zero.mpr u.ne')).mp d).symm.trans (by simp))
    · rw [u]
    rw [uIcc_of_ge u.le] at c hx
    obtain ⟨_,_,d⟩ := exists_hasDerivAt_eq_slope F (fun _ => (0:ℝ)) u c
      (fun t ht => a.radial_D p n (hx t (Ioo_subset_Icc_self ht)) v ht.2.ne)
    exact (sub_eq_zero.mp (((eq_div_iff (sub_ne_zero.mpr u.ne')).mp d).symm.trans (by simp))).symm
  rw [a.radial_dot p n (hx x right_mem_uIcc)]
  simpa [F,a.center,V_zero] using e

#print axioms Data.radial_dot
#print axioms Data.unit_speed
#print axioms Data.gauss_D
#print axioms Data.killing
#print axioms conserve
end PC3461.Field
end
