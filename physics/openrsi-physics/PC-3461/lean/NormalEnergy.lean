import NormalRegion

/- Radial distance cannot increase under a centered metric-preserving
chart map. For the squared radius q of the image curve, the derivative
of q(t)/t is bounded by the constant squared speed. The divided
difference at zero justifies the endpoint without a singular estimate. -/
open Set Filter Topology
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1450000
noncomputable section
namespace PC3461.Field
open LensTorus PC3461.Action

theorem energy_bound {q d : ℝ → ℝ} {A : ℝ} (z : q 0=0) (e : d 0=0)
    (h : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt q (d t) t)
    (b : ∀ t ∈ Ioo (0:ℝ) 1, d t*t-q t ≤ t^2*A) : q 1≤A := by
  let F (t : ℝ) := dslope q 0 t-t*A
  have c : ContinuousOn F (Icc (0:ℝ) 1) := by
    apply ContinuousOn.sub _ (by fun_prop)
    intro t ht
    apply ContinuousAt.continuousWithinAt
    by_cases k : t=0
    · subst t
      exact continuousAt_dslope_same.mpr (h _ ht).differentiableAt
    exact (continuousAt_dslope_of_ne k).mpr (h _ ht).continuousAt
  have f (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
      HasDerivAt F ((d t*t-q t)/t^2-A) t := by
    have w := ((h t (Ioo_subset_Icc_self ht)).div (hasDerivAt_id' t) ht.1.ne').sub
      ((hasDerivAt_id' t).mul_const A)
    simp only [mul_one,one_mul] at w
    apply w.congr_of_eventuallyEq
    filter_upwards [eventually_ne_nhds ht.1.ne'] with x hx
    simp [F,dslope_of_ne _ hx,slope_def_field,z]
  have a : AntitoneOn F (Icc (0:ℝ) 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) c
    · rw [interior_Icc]
      exact fun t ht => (f t ht).differentiableAt.differentiableWithinAt
    rw [interior_Icc]
    intro t ht
    rw [(f t ht).deriv,sub_nonpos,div_le_iff₀ (sq_pos_of_pos ht.1),mul_comm A]
    exact b t ht
  have m := a (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
  have r := (h 0 (left_mem_Icc.mpr zero_le_one)).deriv
  simpa [F,dslope_same,dslope_of_ne _ (one_ne_zero : (1:ℝ) ≠ 0),r,e,slope_def_field,z,
    sub_nonpos] using m

namespace Atlas
variable {H : Type*} [TopologicalSpace H] [AddAction Torus H]
  {a : Atlas H} {p : H} {r : ℝ} {s : Torus} {x : T}

theorem dot_D (a : Atlas H) (p : H) {f : ℝ → T} {v : T} {t : ℝ} (h : HasDerivAt f v t) :
    HasDerivAt (fun y => dot (f y) (f y)) (2*dot (f t) v) t := by
  have d := ((hasDerivAt_const t (a.g p 0)).clm_apply h).clm_apply h
  simp only [zero_apply,zero_add,a.center] at d
  apply d.congr_deriv
  rw [dot_comm v]
  ring

namespace Region
variable (j : Region a p r)
include j

theorem image (hs : s +ᵥ p=p) (hx : x ∈ round r) :
    Action.move (a.coord p) s x ∈ (a.coord p).source :=
  (a.coord p).map_target (j.hits s hs x hx)

theorem ray_D (hs : s +ᵥ p=p) (hx : x ∈ round r) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    HasDerivAt (fun y : ℝ => Action.move (a.coord p) s (y • x))
      (fderiv ℝ (Action.move (a.coord p) s) (t • x) x) t := by
  have k := round_scale hx ht
  have d := (a.smooth_move s (j.source k) (j.hits s hs _ k)).differentiableAt (by simp)
  exact d.hasFDerivAt.comp_hasDerivAt t
    (show HasDerivAt (fun y : ℝ => y • x) x t by simpa using! (hasDerivAt_id' t).smul_const x)

theorem speed (hs : s +ᵥ p=p) (hx : x ∈ round r) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    let y := Action.move (a.coord p) s (t • x)
    let v := fderiv ℝ (Action.move (a.coord p) s) (t • x) x
    a.g p y v v = dot x x := by
  have k := round_scale hx ht
  have m := (a.invariant p p _ _ (j.source k) (j.hits s hs _ k)).1 x x
  apply m.trans
  by_cases z : t=0
  · rw [z,zero_smul,a.center]
  have h := a.gauss p _ (j.source k) x
  rw [map_smul,smul_apply,smul_eq_mul,dot_smul'] at h
  exact mul_left_cancel₀ z h

theorem bound (hs : s +ᵥ p=p) (hx : x ∈ round r) :
    dot (Action.move (a.coord p) s x) (Action.move (a.coord p) s x) ≤ dot x x := by
  let F (t : ℝ) := Action.move (a.coord p) s (t • x)
  let v (t : ℝ) := fderiv ℝ (Action.move (a.coord p) s) (t • x) x
  have e : F 0=0 := by simp [F,a.fix hs]
  have b : dot (F 1) (F 1) ≤ dot x x := by
    apply energy_bound (q:=fun t => dot (F t) (F t)) (d:=fun t => 2*dot (F t) (v t))
      (by simp [e,dot]) (by simp [e,dot]) (fun _ ht => a.dot_D p (j.ray_D hs hx ht))
    intro t ht
    have k := Ioo_subset_Icc_self ht
    have z : F t ∈ (a.coord p).source := j.image hs (round_scale hx k)
    have m : a.g p (F t) (v t) (v t)=dot x x := j.speed hs hx k
    have h : 0 ≤ a.g p (F t) (F t-t • v t) (F t-t • v t) := by
      by_cases n : F t-t • v t=0
      · simp [n]
      exact (a.positive _ _ z _ n).le
    simp only [map_sub,map_smul,sub_apply,smul_apply,smul_eq_mul] at h
    rw [a.sym _ _ z (v t) (F t),a.gauss _ _ z,a.gauss _ _ z,m] at h
    linarith
  simpa [F] using b

#print axioms energy_bound
#print axioms dot_D
#print axioms speed
#print axioms bound
end Region
end Atlas
end PC3461.Field
end
