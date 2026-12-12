import BifurcationPair

/- Differentiate jointly analytic extensions at the singular end only
in the launch parameter. The resulting derivative has a continuous
one-sided trace there. -/
open Set Metric Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 250000
noncomputable section
namespace PC3461.Bifurcation
open AdSResponse AdSSection Match Negative
attribute [local fun_prop] analyticAt_fst analyticAt_snd AnalyticAt.prod

def Extends (f : ℝ → ℝ → ℝ) (b x : ℝ) :=
  ∃ F : ℝ × ℝ → ℝ, AnalyticAt ℝ F (b,x) ∧
    ∀ᶠ z in 𝓝 (b,x), -1≤z.2 → f z.1 z.2=F z

def partial₁ (f : ℝ → ℝ → ℝ) (b x : ℝ) := deriv (fun c => f c x) b

variable {b t κ x : ℝ} {f : ℝ → ℝ → ℝ}

theorem Extends.actual (h : Extends f b x) (i : -1<x) :
    AnalyticAt ℝ (fun z : ℝ × ℝ => f z.1 z.2) (b,x) := by
  obtain ⟨F,a,e⟩ := h
  apply a.congr
  filter_upwards [e,(continuous_snd.tendsto (b,x)).eventually (lt_mem_nhds i)] with z l v
  exact (l v.le).symm

theorem Extends.keep (h : Extends f b x) : Extends (fun _ => f b) b x := by
  obtain ⟨F,a,e⟩ := h
  have d : AnalyticAt ℝ (fun z : ℝ × ℝ => (b,z.2)) (b,x) := by fun_prop
  refine ⟨_,a.comp (f:=fun z : ℝ × ℝ => (b,z.2)) d,?_⟩
  filter_upwards [d.continuousAt.eventually e] with z l
  exact l

theorem Extends.joint (h : Extends f b x) (i : -1≤x) :
    AnalyticAt ℝ (fun c => f c x) b := by
  obtain ⟨F,a,e⟩ := h
  have d : AnalyticAt ℝ (fun c => (c,x)) b := by fun_prop
  apply (a.comp (f:=fun c => (c,x)) d).congr
  filter_upwards [d.continuousAt.eventually e] with c l
  exact (l i).symm

theorem Extends.trace (h : Extends f b x) (i : -1≤x) :
    ContinuousWithinAt (f b) (Ici (-1)) x := by
  obtain ⟨F,a,e⟩ := h
  have d : AnalyticAt ℝ (fun v => (b,v)) x := by fun_prop
  apply (a.comp d).continuousAt.continuousWithinAt.congr_of_eventuallyEq _ (e.self_of_nhds i)
  filter_upwards [(d.continuousAt.eventually e).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin]
    with v l j
  exact l j

theorem Extends.partial₁ (h : Extends f b x) : Extends (Bifurcation.partial₁ f) b x := by
  obtain ⟨F,a,e⟩ := h
  let H := fun z : ℝ × ℝ => fderiv ℝ F z (1,0)
  have j : AnalyticAt ℝ H (b,x) :=
    ((ContinuousLinearMap.apply ℝ ℝ ((1,0):ℝ × ℝ)).analyticAt _).comp a.fderiv
  refine ⟨H,j,?_⟩
  filter_upwards [eventually_eventually_nhds.mpr e,a.eventually_analyticAt] with z l c m
  have d : HasDerivAt (fun t => F (t,z.2)) (H z) z.1 :=
    c.differentiableAt.hasFDerivAt.comp_hasDerivAt (f:=fun t => (t,z.2)) z.1
      ((hasDerivAt_id' _).prodMk (hasDerivAt_const _ _))
  have r : Tendsto (fun t => (t,z.2)) (𝓝 z.1) (𝓝 z) := tendsto_id.prodMk_nhds tendsto_const_nhds
  apply HasDerivAt.deriv (f:=fun c => f c z.2)
  apply d.congr_of_eventuallyEq
  filter_upwards [r.eventually l] with t k
  exact k m

theorem Region.extend (h : Region b t) (p : 0<κ) {g : Data → ℝ → ℝ}
    (q : Half g (coordinate b t κ x) (launch b t κ)) :
    Extends (fun c y => g (launch c t κ) (coordinate c t κ y)) b x := by
  obtain ⟨F,a,e⟩ := q
  have d : AnalyticAt ℝ (fun z : ℝ × ℝ => (coordinate z.1 t κ z.2,launch z.1 t κ)) (b,x) := by
    unfold coordinate launch spin nearP nearG Nodal.kerr mid scale
    fun_prop (disch := norm_num [h.pos.ne',h.forward.ne'])
  refine ⟨_,a.comp (f:=fun z : ℝ × ℝ => (coordinate z.1 t κ z.2,launch z.1 t κ)) d,?_⟩
  filter_upwards [d.continuousAt.eventually e,
    (continuous_fst.tendsto (b,x)).eventually (lt_mem_nhds h.pos)] with z m l j
  have t' : 0<scale z.1 t κ := div_pos p (mul_pos (mul_pos (by norm_num) l) h.forward)
  exact m (mul_nonneg t'.le (by linarith))

theorem Region.wave_ext (h : Region b t) (p : 0<κ) (i : x ∈ Ico (-1:ℝ) 1) :
    Extends (fun c => wave c t κ) b x :=
  h.extend p (mode_half (h.affine κ) (h.ready p i))

theorem Region.current_ext (h : Region b t) (p : 0<κ) (i : x ∈ Ico (-1:ℝ) 1) :
    Extends (fun c => current c t κ) b x := by
  obtain ⟨W,w,e⟩ := h.wave_ext p i
  have o : Extends (fun c => curve c t κ) b x := h.extend p (bend_half (h.affine κ) (h.ready p i))
  obtain ⟨B,v,u⟩ := o
  refine ⟨fun z => shape t z.2^3*
    (-10*B z/(scale z.1 t κ*z.1)-3*speed t z.2*W z),?_,?_⟩
  · have y : AnalyticAt ℝ (fun z : ℝ × ℝ => scale z.1 t κ) (b,x) := by
      unfold scale
      fun_prop (disch := norm_num [h.pos.ne',h.forward.ne'])
    unfold shape speed
    fun_prop (disch := exact (mul_pos (h.scale_pos p) h.pos).ne')
  filter_upwards [e,u] with z j k m
  simp only [current,j m,k m]

theorem Region.compare_ext (h : Region b t) (p : 0<κ) (i : x ∈ Ico (-1:ℝ) 1) :
    Extends (compare b t κ) b x := by
  obtain ⟨W,w,e⟩ := h.wave_ext p i
  obtain ⟨J,j,r⟩ := h.current_ext p i
  obtain ⟨A,a,v⟩ := (h.wave_ext p i).keep
  obtain ⟨B,d,u⟩ := (h.current_ext p i).keep
  refine ⟨fun z => A z*J z-B z*W z,by fun_prop,?_⟩
  filter_upwards [e,r,v,u] with z l m n s i'
  simp only [compare,cross,l i',m i',n i',s i']

theorem Region.half_wave (h : Region b t) (p : 0<κ) :
    ContinuousOn (wave b t κ) (Ico (-1) 1) :=
  fun _ i => ((h.wave_ext p i).trace i.1).mono Ico_subset_Ici_self

theorem Region.half_current (h : Region b t) (p : 0<κ) :
    ContinuousOn (current b t κ) (Ico (-1) 1) :=
  fun _ i => ((h.current_ext p i).trace i.1).mono Ico_subset_Ici_self

#print axioms Region.compare_ext
#print axioms Extends.partial₁
end PC3461.Bifurcation
end
