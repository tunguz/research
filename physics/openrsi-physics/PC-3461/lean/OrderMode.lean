import OrderCount

/- The mode is the specified quotient G'''/G. Its divergence equation
follows from the conserved-flux equation once and the area acceleration. -/
open Set Metric Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 500000
noncomputable section
namespace PC3461.Nodal
open AdSResponse AdSSection Match Negative
attribute [local fun_prop] analyticAt_fst analyticAt_snd AnalyticAt.prod

variable (u : Root) {x : ℝ}

theorem balance_open (h : x ∈ Ioo 0 (extent u)) :
    area u x * deriv (mode u) x +
      3*deriv (area u) x*mode u x = -10*jet 2 u x := by
  have m : segment u ∈ 𝓝 x := Icc_mem_nhds h.1 h.2
  simpa only [derivWithin_of_mem_nhds m] using balance u (Ioo_subset_Icc_self h)

theorem Sturm (h : x ∈ Ioo 0 (extent u)) :
    HasDerivAt (fun y => area u y ^ 4 * deriv (mode u) y)
      ((6-28*warp u x)*area u x ^ 3 * mode u x) x := by
  have m : segment u ∈ 𝓝 x := Icc_mem_nhds h.1 h.2
  have q := ((smooth_q u).contDiffAt m).differentiableAt (by simp)
  have w := ((smooth_mode u).contDiffAt m).differentiableAt (by simp)
  have r : HasDerivAt (deriv (area u)) (-2+6*warp u x) x :=
    ((prof u).sys.acc x h).congr_deriv (by unfold warp; ring)
  let f := fun y => area u y ^ 3 *
    (-10*jet 2 u y - 3*deriv (area u) y*mode u y)
  have e : (fun y => area u y ^ 4 * deriv (mode u) y) =ᶠ[𝓝 x] f := by
    filter_upwards [isOpen_Ioo.mem_nhds h] with y hy
    unfold f
    rw [← balance_open u hy]
    ring
  have d := (q.hasDerivAt.fun_pow 3).fun_mul (((jet_d u 2 h).const_mul (-10)).fun_sub
    ((r.const_mul 3).fun_mul w.hasDerivAt))
  have l : jet 3 u x=warp u x*mode u x := by
    have p := pg u (Ioo_subset_Icc_self h)
    unfold mode
    field_simp
  refine (d.congr_deriv ?_).congr_of_eventuallyEq e
  change 3*area u x ^ 2*deriv (area u) x *
    (-10*jet 2 u x - 3*deriv (area u) x*mode u x) + area u x ^ 3 *
    (-10*jet 3 u x - (3*(-2+6*warp u x)*mode u x +
      (3*deriv (area u) x)*deriv (mode u) x)) = _
  rw [← balance_open u h,l]
  ring

def nodes (g : ℝ → ℝ) (r : ℝ) :=
  {x ∈ Ioo 0 r | iteratedDeriv 3 g x / g x=0}

variable {u : Root} {g p q : ℝ → ℝ} {r : ℝ}

theorem represents (h : Negative.System (-1) 1 u.val.2.2 0 r g p q)
    (a : g 0=u.val.1) (b : p 0=u.val.2.1) (s : derivWithin q (Icc 0 r) 0=1) :
    extent u=r ∧ EqOn (warp u) g (segment u) ∧ EqOn (area u) q (segment u) := by
  obtain ⟨e,f,_,k⟩ := Negative.unique (prof u).sys h ((prof u).slope.trans s.symm)
    ((prof u).first.trans a.symm) ((prof u).second.trans b.symm)
  exact ⟨e,f,k⟩

theorem physical (h : Negative.System (-1) 1 u.val.2.2 0 r g p q)
    (a : g 0=u.val.1) (b : p 0=u.val.2.1) (s : derivWithin q (Icc 0 r) 0=1) :
    BijOn (fun t => t*r) (zeros u) (nodes g r) := by
  obtain ⟨e,f,_⟩ := represents h a b s
  subst r
  have equiv (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
      t*extent u ∈ nodes g (extent u) ↔ value u t=0 := by
    have i := scaled_interior u ht
    have m : warp u =ᶠ[𝓝 (t*extent u)] g := by
      filter_upwards [isOpen_Ioo.mem_nhds i] with y hy
      exact f (Ioo_subset_Icc_self hy)
    have k := (pg u (Ioo_subset_Icc_self i)).trans_eq m.self_of_nhds
    simp only [nodes,mem_ofPred_eq,i,true_and,value,clip_eq (Ioo_subset_Icc_self ht),jet_eq u 3 i,
      m.iteratedDeriv_eq 3,div_eq_zero_iff,k.ne',or_false]
  refine ⟨fun t ht => (equiv t ht.1).mpr ht.2,fun _ _ _ _ e => mul_right_cancel₀ (pos u).ne' e,?_⟩
  intro y hy
  have z := div_mul_cancel₀ y (pos u).ne'
  have i : y/extent u ∈ Ioo (0:ℝ) 1 := ⟨div_pos hy.1.1 (pos u),(div_lt_one (pos u)).mpr hy.1.2⟩
  exact ⟨y/extent u,⟨i,(equiv _ i).mp (by rwa [z])⟩,z⟩

theorem count (n : nonlinear u) (h : Negative.System (-1) 1 u.val.2.2 0 r g p q)
    (a : g 0=u.val.1) (b : p 0=u.val.2.1) (s : derivWithin q (Icc 0 r) 0=1) :
    (nodes g r).Finite ∧ (nodes g r).ncard=order u :=
  ⟨(physical h a b s).finite_iff_finite.mp (locations n).1,(physical h a b s).ncard_eq.symm⟩

#print axioms Sturm
#print axioms count
end PC3461.Nodal
end
