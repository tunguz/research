import NormalEnergy

/- Apply the radial estimate to the inverse as well. Equality of the
squared radii and the metric then forces equality in the energy
estimate. Each image ray is linear with the initial derivative. -/
open Set Filter Topology
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace PC3461.Field
open LensTorus PC3461.Action

theorem linear_ray {f v : ℝ → T} (z : f 0=0)
    (d : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt f (v t) t)
    (m : ∀ t ∈ Ioo (0:ℝ) 1, f t=t • v t) : f 1 = v 0 := by
  have c (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : ContinuousAt (dslope f 0) t := by
    by_cases i : t=0
    · subst t
      exact continuousAt_dslope_same.mpr (d _ ht).differentiableAt
    exact (continuousAt_dslope_of_ne i).mpr (d _ ht).continuousAt
  have j (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) : HasDerivAt (dslope f 0) 0 t := by
    have b := (hasDerivAt_inv ht.1.ne').smul (d t (Ioo_subset_Icc_self ht))
    have a : HasDerivAt (fun x : ℝ => x⁻¹ • f x) 0 t := by
      apply b.congr_deriv
      rw [m t ht,smul_smul,← add_smul,show t⁻¹+ -(t^2)⁻¹*t=0 by
        field_simp [ht.1.ne']; ring,zero_smul]
    apply a.congr_of_eventuallyEq
    filter_upwards [eventually_ne_nhds ht.1.ne'] with y hy
    simp [dslope_of_ne _ hy,slope_def_module,z]
  have k (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : dslope f 0 t=dslope f 0 (1/2) := by
    have i : t ∈ closure (Ioo (0:ℝ) 1) := by rw [closure_Ioo (by norm_num : (0:ℝ) ≠ 1)]; exact ht
    refine tendsto_nhds_unique_of_frequently_eq (c _ ht).tendsto tendsto_const_nhds ?_
    exact (mem_closure_iff_frequently.mp i).mono (fun x hx =>
      isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
        (fun y hy => (j y hy).differentiableAt.differentiableWithinAt) (fun y hy => (j y hy).deriv)
        hx (by constructor <;> norm_num))
  have w := (k 1 (right_mem_Icc.mpr zero_le_one)).trans (k 0 (left_mem_Icc.mpr zero_le_one)).symm
  simpa [dslope_same,dslope_of_ne _ (one_ne_zero : (1:ℝ)≠0),slope_def_module,z,
    (d 0 (left_mem_Icc.mpr zero_le_one)).deriv] using w

namespace Atlas.Region
variable {H : Type*} [TopologicalSpace H] [AddAction Torus H]
  {a : Atlas H} {p : H} {r : ℝ} {s : Torus} {x : T}
  (j : Region a p r) (hs : s +ᵥ p=p) (hx : x ∈ round r)
include j hs hx

theorem norm : dot (Action.move (a.coord p) s x) (Action.move (a.coord p) s x)=dot x x := by
  have i : Action.move (a.coord p) s x ∈ round r := lt_of_le_of_lt (j.bound hs hx) hx
  apply le_antisymm (j.bound hs hx)
  have k := j.bound (show -s +ᵥ p=p by simpa only [hs] using neg_vadd_vadd s p) i
  have e : Action.move (a.coord p) (-s) (Action.move (a.coord p) s x) = x := by
    rw [Action.move,Action.move,(a.coord p).right_inv (j.hits s hs x hx),neg_vadd_vadd,
      (a.coord p).left_inv (j.source hx)]
  rwa [e] at k

theorem radial_D :
    Action.move (a.coord p) s x = fderiv ℝ (Action.move (a.coord p) s) x x := by
  let f := Action.move (a.coord p) s
  let y := f x
  let v := fderiv ℝ f x x
  have d : HasDerivAt (fun t : ℝ => t • x) x 1 := by
    simpa using! (hasDerivAt_id' (1:ℝ)).smul_const x
  have i := (a.smooth_move _ (j.source hx) (j.hits _ hs _ hx)).differentiableAt (by simp)
  have m : HasDerivAt (fun t : ℝ => f (t • x)) v 1 :=
    i.hasFDerivAt.comp_hasDerivAt_of_eq 1 d (by simp)
  have eq : (fun t : ℝ => dot (f (t • x)) (f (t • x))) =ᶠ[𝓝 1]
      (fun t : ℝ => dot (t • x) (t • x)) := by
    filter_upwards [d.continuousAt.eventually ((round_open r).eventually_mem
      (show (1:ℝ) • x ∈ _ by simpa using hx))] with t ht
    exact j.norm hs ht
  have h := (a.dot_D p m).unique ((a.dot_D p d).congr_of_eventuallyEq eq)
  simp only [one_smul] at h
  have e : dot y v=dot x x := mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0) h
  have e' : dot y y=dot x x := j.norm hs hx
  have b : a.g p y v v=dot x x :=
    ((a.invariant p p _ _ (j.source hx) (j.hits _ hs _ hx)).1 x x).trans (a.gauss _ _ (j.source hx) _)
  have u : y ∈ (a.coord p).source := j.image hs hx
  apply sub_eq_zero.mp
  change y-v=0
  by_contra no
  have l := a.positive _ _ u _ no
  simp only [map_sub,sub_apply] at l
  rw [a.sym _ _ u v y,a.gauss _ _ u,a.gauss _ _ u,b,e,e'] at l
  linarith

theorem linear : Action.move (a.coord p) s x=R (a.coord p) s x := by
  let f := Action.move (a.coord p) s
  have b := linear_ray (f:=fun t : ℝ => f (t • x))
    (v:=fun t : ℝ => fderiv ℝ f (t • x) x) (by simp [f,a.fix hs])
    (fun _ ht => j.ray_D hs hx ht) (fun t ht => by
      have k := j.radial_D hs (round_scale hx (Ioo_subset_Icc_self ht))
      rwa [map_smul] at k)
  simpa [f,R] using b

theorem radial : s +ᵥ a.coord p x = a.coord p (R (a.coord p) s x) := by
  rw [← j.linear hs hx,Action.move,(a.coord p).right_inv (j.hits s hs x hx)]

#print axioms linear_ray
#print axioms norm
#print axioms radial_D
#print axioms linear
#print axioms radial
end Atlas.Region
end PC3461.Field
end
