import OrderNormalized

/- The removable quotient is single-valued on the closure of the
non-affine set, even where analytic extensions away from that set
need not be unique. Take the limit at a fixed relative position. -/
open Set Metric Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 500000
noncomputable section
namespace PC3461.Nodal
open AdSResponse AdSSection Match Negative
attribute [local fun_prop] analyticAt_fst analyticAt_snd AnalyticAt.prod


def live : Set Root := {u | nonlinear u}
def regularClosure : Set Root := closure live
def approach (u : Root) := 𝓝[live] u

def along (u : Root) (x : ℝ) (v : Root) := (x/extent u * extent v,v)
def curvature (u : Root) (x : ℝ) :=
  limUnder (approach u) (fun v => jet 2 v (along u x v).1 / defect v)

def Extends (f : Root → ℝ → ℝ) (x : ℝ) (u : Root) :=
  ∃ H : Frame → ℝ, AnalyticAt ℝ H (x,u.val) ∧
    ∀ᶠ p : Sample in 𝓝 (x,u), p.1 ∈ segment p.2 → p.2 ∈ regularClosure →
      f p.2 p.1=H (ambient p)

variable {u : Root} {x : ℝ} {f : Root → ℝ → ℝ}

theorem approaching (b : u ∈ regularClosure) : (approach u).NeBot :=
  mem_closure_iff_nhdsWithin_neBot.mp b

theorem along_at (u : Root) (x : ℝ) : Tendsto (along u x) (approach u) (𝓝 (x,u)) := by
  have c : Continuous (along u x) :=
    (continuous_const.mul continuous_extent).prodMk continuous_id
  simpa only [along,div_mul_cancel₀ _ (pos u).ne'] using (c.tendsto u).mono_left
    (show approach u ≤ 𝓝 u from nhdsWithin_le_nhds)

theorem along_mem (i : x ∈ segment u) (v : Root) : (along u x v).1 ∈ segment v :=
  unit.mpr (show (x/extent u,v).1 ∈ Icc (0:ℝ) 1 from
    ⟨div_nonneg i.1 (pos u).le,(div_le_one (pos u)).mpr i.2⟩)

private theorem curvature_identify {H : Frame → ℝ} (i : x ∈ segment u) (b : u ∈ regularClosure)
    (a : AnalyticAt ℝ H (x,u.val))
    (e : ∀ᶠ p : Sample in 𝓝 (x,u), p.1 ∈ segment p.2 → nonlinear p.2 →
      jet 2 p.2 p.1 / defect p.2=H (ambient p)) :
    curvature u x=H (x,u.val) := by
  have := approaching b
  apply Tendsto.limUnder_eq
  have k := a.continuousAt.tendsto.comp ((ambient_cont.tendsto (x,u)).comp (along_at u x))
  apply k.congr'
  filter_upwards [(along_at u x).eventually e,self_mem_nhdsWithin (s:=live) (a:=u)] with v h m
  exact (h (along_mem i v) m).symm

theorem extends_curvature (u : Root) (i : x ∈ segment u) : Extends curvature x u := by
  obtain ⟨H,a,e⟩ := divide_second u i
  refine ⟨H,a,?_⟩
  filter_upwards [eventually_eventually_nhds.mpr e,
    (ambient_cont.tendsto (x,u)).eventually a.eventually_analyticAt] with p q l w m
  exact curvature_identify w m l q

theorem curvature_live (h : nonlinear u) (i : x ∈ segment u) :
    curvature u x=jet 2 u x/defect u := by
  obtain ⟨H,a,e⟩ := divide_second u i
  exact (curvature_identify i (subset_closure (s:=live) h) a e).trans (e.self_of_nhds i h).symm

theorem Extends.next (h : Extends f x u) :
    Extends (fun z => derivWithin (f z) (segment z)) x u := by
  obtain ⟨H,a,e⟩ := h
  let F := fun p : Frame => fderiv ℝ H p (1,0)
  have m : AnalyticAt ℝ F (x,u.val) :=
    ((ContinuousLinearMap.apply ℝ ℝ ((1,0):Frame)).analyticAt _).comp a.fderiv
  refine ⟨F,m,?_⟩
  filter_upwards [eventually_eventually_nhds.mpr e,
    (ambient_cont.tendsto (x,u)).eventually a.eventually_analyticAt] with p j b l i
  have d : HasDerivAt (fun t => H (t,p.2.val)) (F (ambient p)) p.1 :=
    b.differentiableAt.hasFDerivAt.comp_hasDerivAt (f:=fun t => (t,p.2.val)) p.1
      ((hasDerivAt_id' _).prodMk (hasDerivAt_const _ _))
  have r : Tendsto (fun t => (t,p.2)) (𝓝 p.1) (𝓝 p) := tendsto_id.prodMk_nhds tendsto_const_nhds
  have y : f p.2 =ᶠ[𝓝[segment p.2] p.1] (fun t => H (t,p.2.val)) := by
    filter_upwards [(r.eventually j).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin]
      with t jt lt
    exact jt lt i
  exact (d.hasDerivWithinAt.congr_of_eventuallyEq_of_mem y l).derivWithin
    (uniqueDiffOn_Icc (pos p.2) _ l)

theorem Extends.slice (h : Extends f x u) (b : u ∈ regularClosure) (hx : x ∈ Ioo 0 (extent u)) :
    AnalyticAt ℝ (f u) x := by
  obtain ⟨H,a,e⟩ := h
  refine (a.comp (f:=fun t => (t,u.val)) (analyticAt_id.prod analyticAt_const)).congr ?_
  have r : Tendsto (fun t => (t,u)) (𝓝 x) (𝓝 (x,u)) := tendsto_id.prodMk_nhds tendsto_const_nhds
  filter_upwards [r.eventually e,isOpen_Ioo.mem_nhds hx] with t ht i
  exact (ht (Ioo_subset_Icc_self i) b).symm

open scoped ContDiff in
theorem Extends.smooth (h : Extends f x u) (b : u ∈ regularClosure) (hx : x ∈ segment u) :
    ContDiffWithinAt ℝ ∞ (f u) (segment u) x := by
  obtain ⟨H,a,e⟩ := h
  have r : Tendsto (fun t => (t,u)) (𝓝 x) (𝓝 (x,u)) := tendsto_id.prodMk_nhds tendsto_const_nhds
  have d : AnalyticAt ℝ (fun t => H (t,u.val)) x := a.comp (f:=fun t => (t,u.val))
    (analyticAt_id.prod analyticAt_const)
  apply d.contDiffAt.contDiffWithinAt.congr_of_eventuallyEq _ (e.self_of_nhds hx b)
  filter_upwards [(r.eventually e).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t j i
  exact j i b

theorem Extends.limit {ι : Type} {l : Filter ι} {g : ι → Sample} (h : Extends f x u)
    (b : u ∈ regularClosure) (hx : x ∈ segment u) (a : Tendsto g l (𝓝 (x,u)))
    (i : ∀ᶠ z in l, (g z).1 ∈ segment (g z).2 ∧ (g z).2 ∈ regularClosure) :
    Tendsto (fun z => f (g z).2 (g z).1) l (𝓝 (f u x)) := by
  obtain ⟨H,v,e⟩ := h
  rw [e.self_of_nhds hx b]
  refine (v.continuousAt.tendsto.comp ((ambient_cont.tendsto (x,u)).comp a)).congr' ?_
  filter_upwards [i,a.eventually e] with z j k
  exact (k j.1 j.2).symm

#print axioms extends_curvature
#print axioms curvature_live
#print axioms Extends.next
#print axioms Extends.limit
end PC3461.Nodal
end
