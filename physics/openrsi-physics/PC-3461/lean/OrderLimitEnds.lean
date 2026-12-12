import OrderLimit

/- At the first end the normalization is explicit. The corresponding
normalization at the opposite end differs by a continuous multiplier
whose product with its reflected value is one. Thus the limiting mode
cannot disappear at either endpoint. -/
open Set Metric Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 500000
noncomputable section
namespace PC3461.Nodal
open AdSResponse AdSSection Match Negative
attribute [local fun_prop] analyticAt_fst analyticAt_snd AnalyticAt.prod


def factor (u : Root) := 2*u.val.1*u.val.2.1
def ratio (u : Root) :=
  factor (swap u)*(-(extent u/extent (swap u)))^2*curvature u (extent u)

variable {u : Root}

theorem inside (h : nonlinear u) : u ∈ regularClosure := subset_closure (s:=live) h

theorem nonlinear_reverse (h : nonlinear u) : nonlinear (swap u) := by
  by_contra n
  obtain ⟨α,p,_,j⟩ := reflected_jet u
  have i := left_mem_Icc.mpr (pos (swap u)).le
  have w := (j 2 i).symm.trans (zero_jet n i)
  simp only [zero_div,sub_zero] at w
  exact (mul_ne_zero (pow_ne_zero 2 (neg_ne_zero.mpr (div_ne_zero one_ne_zero p.ne')))
    (far_bend h)) w

theorem reverse_closure (b : u ∈ regularClosure) : swap u ∈ regularClosure :=
  map_mem_closure swap_cont b
    (show MapsTo swap live live from fun _ h => nonlinear_reverse h)

theorem factor_cont : Continuous factor := by unfold factor; fun_prop

theorem defect_factor (u : Root) : defect u=factor u*jet 2 u 0 := by
  rw [defect_jet,factor,warp,(prof u).first,(prof u).second]

theorem initial (b : u ∈ regularClosure) : factor u*curvature u 0=1 := by
  have := approaching b
  have j := left_mem_Icc.mpr (pos u).le
  have l := (extends_curvature u j).limit b j (along_at u 0)
    ((show ∀ᶠ v in approach u, nonlinear v from self_mem_nhdsWithin).mono fun v n =>
      ⟨along_mem j v,inside n⟩)
  simp only [along,zero_div,zero_mul] at l
  have f := (factor_cont.tendsto u).mono_left (show approach u≤𝓝 u from nhdsWithin_le_nhds)
  apply tendsto_nhds_unique_of_eventuallyEq (f.mul l) tendsto_const_nhds
  filter_upwards [self_mem_nhdsWithin (s:=live) (a:=u)] with v n
  rw [curvature_live n (left_mem_Icc.mpr (pos v).le),← mul_div_assoc,← defect_factor]
  exact div_self (sub_ne_zero.mpr n)

theorem ratio_live (h : nonlinear u) : ratio u=defect (swap u)/defect u := by
  obtain ⟨α,p,l,j⟩ := reflected_jet u
  have w := j 2 (left_mem_Icc.mpr (pos (swap u)).le)
  simp only [zero_div,sub_zero] at w
  have e : extent u/extent (swap u)=1/α := by
    rw [l]
    field_simp [(pos u).ne']
  rw [ratio,e,curvature_live h (right_mem_Icc.mpr (pos u).le),defect_factor (swap u),w]
  ring

theorem ratio_limit (b : u ∈ regularClosure) :
    Tendsto ratio (approach u) (𝓝 (ratio u)) := by
  have j := right_mem_Icc.mpr (pos u).le
  have l := (extends_curvature u j).limit b j (along_at u (extent u))
    ((show ∀ᶠ v in approach u, nonlinear v from self_mem_nhdsWithin).mono fun v n =>
      ⟨along_mem j v,inside n⟩)
  simp only [along,div_self (pos u).ne',one_mul] at l
  have c : Continuous (fun v => factor (swap v)*(-(extent v/extent (swap v)))^2) := by
    have r := swap_cont
    have q := continuous_extent
    have m := factor_cont
    fun_prop (disch := intro; exact (pos _).ne')
  exact ((c.tendsto u).mono_left (show approach u≤𝓝 u from nhdsWithin_le_nhds)).mul l

theorem ratio_pair (b : u ∈ regularClosure) : ratio u*ratio (swap u)=1 := by
  have := approaching b
  have t : Tendsto swap (approach u) (approach (swap u)) :=
    swap_cont.continuousAt.continuousWithinAt.tendsto_nhdsWithin
      (show MapsTo swap live live from fun _ h => nonlinear_reverse h)
  have v := (ratio_limit b).mul ((ratio_limit (reverse_closure b)).comp t)
  apply tendsto_nhds_unique_of_eventuallyEq v tendsto_const_nhds
  filter_upwards [self_mem_nhdsWithin (s:=live) (a:=u)] with z hz
  have p : nonlinear z := hz
  have i := nonlinear_reverse p
  simp only [Function.comp_apply,ratio_live p,ratio_live i,Match.twice]
  have l : defect z ≠ 0 := sub_ne_zero.mpr p
  have r : defect (swap z) ≠ 0 := sub_ne_zero.mpr i
  field_simp

theorem limit_ends (b : u ∈ regularClosure) :
    weighted u 0≠0 ∧ weighted u (extent u)≠0 := by
  have p (x) (i : x ∈ segment u) (z : area u x=0) (w : weighted u x=0) :
      curvature u x=0 := by
    have e := limit_balance b i
    simp only [z,w,zero_mul,mul_zero] at e
    linarith
  constructor
  · intro w
    have j := initial b
    rw [p _ (left_mem_Icc.mpr (pos u).le) (prof u).sys.qa w,mul_zero] at j
    exact zero_ne_one j
  intro w
  have j := ratio_pair b
  rw [ratio,p _ (right_mem_Icc.mpr (pos u).le) (prof u).sys.qb w,mul_zero,zero_mul] at j
  exact zero_ne_one j

#print axioms initial
#print axioms ratio_pair
#print axioms limit_ends
end PC3461.Nodal
end
