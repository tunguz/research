import BifurcationAxis

/- A real analytic function on the half-line in the relative sense,
with all four launch data varying. -/
open Set Metric Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 250000
noncomputable section
namespace PC3461.Bifurcation
open AdSResponse AdSSection Match Negative
attribute [local fun_prop] analyticAt_fst analyticAt_snd AnalyticAt.prod

def Ready (a : Data) (x : ℝ) := (x=0 ∧ positive a) ∨ Can a x
def Half (f : Data → ℝ → ℝ) (x : ℝ) (a : Data) :=
  ∃ F : Input → ℝ, AnalyticAt ℝ F (x,a) ∧
    ∀ᶠ z in 𝓝 (x,a), 0≤z.1 → f z.2 z.1=F z

def inward (f : Data → ℝ → ℝ) (a : Data) := derivWithin (f a) (Ici 0)
def raw := inward (inward Nodal.atStart)

variable {a : Data} {x : ℝ} {f : Data → ℝ → ℝ}

theorem Ready.nonneg (h : Ready a x) : 0≤x := by
  rcases h with ⟨rfl,_⟩|⟨_,j⟩
  · exact le_rfl
  exact j.time.le

theorem Ready.pos (h : Ready a x) : positive a := by
  rcases h with i|⟨_,j⟩
  · exact i.2
  exact j.pos

theorem Ready.near (h : Ready a x) : ∀ᶠ z in 𝓝 (x,a), 0≤z.1 → Ready z.2 z.1 := by
  rcases h with ⟨rfl,p⟩|i
  · obtain ⟨F,ε,e,j⟩ := start p
    filter_upwards [ball_mem_nhds ((0:ℝ),a) e,
      (continuous_snd.tendsto ((0:ℝ),a)).eventually (positive_open.eventually_mem p)] with z m l b
    rcases b.eq_or_lt with h|h
    · exact Or.inl ⟨h.symm,l⟩
    rw [mem_ball,Prod.dist_eq,max_lt_iff] at m
    exact Or.inr ⟨_,(j z.2 m.2).2.2.2 z.1
      ⟨h,by simpa [Real.dist_eq,abs_of_pos h] using m.1⟩⟩
  exact (Nodal.propagation i).2.mono fun _ e _ => Or.inr e

theorem Half.next (h : Half f x a) : Half (inward f) x a := by
  obtain ⟨F,b,e⟩ := h
  let H := fun z : Input => fderiv ℝ F z (1,0)
  have j : AnalyticAt ℝ H (x,a) :=
    ((ContinuousLinearMap.apply ℝ ℝ ((1,0):Input)).analyticAt _).comp b.fderiv
  refine ⟨H,j,?_⟩
  filter_upwards [eventually_eventually_nhds.mpr e,b.eventually_analyticAt] with z l c m
  have d : HasDerivAt (fun t => F (t,z.2)) (H z) z.1 :=
    c.differentiableAt.hasFDerivAt.comp_hasDerivAt (f:=fun t => (t,z.2)) z.1
      ((hasDerivAt_id' _).prodMk (hasDerivAt_const _ _))
  have r : Tendsto (fun t => (t,z.2)) (𝓝 z.1) (𝓝 z) := tendsto_id.prodMk_nhds tendsto_const_nhds
  have y' : f z.2 =ᶠ[𝓝[Ici (0:ℝ)] z.1] (fun t => F (t,z.2)) := by
    filter_upwards [(r.eventually l).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin]
      with t jt lt
    exact jt lt
  exact (d.hasDerivWithinAt.congr_of_eventuallyEq_of_mem y' (mem_Ici.mpr m)).derivWithin
    (uniqueDiffOn_Ici _ _ (mem_Ici.mpr m))

theorem Half.actual (h : Half f x a) (m : 0<x) :
    AnalyticAt ℝ (fun z : Input => f z.2 z.1) (x,a) := by
  obtain ⟨F,b,e⟩ := h
  apply b.congr
  filter_upwards [e,(continuous_fst.tendsto (x,a)).eventually (lt_mem_nhds m)] with z j l
  exact (j l.le).symm

open scoped ContDiff in
theorem Half.smooth (h : Half f x a) (m : 0≤x) : ContDiffWithinAt ℝ ∞ (f a) (Ici 0) x := by
  obtain ⟨F,b,e⟩ := h
  have d := b.comp (f:=fun t => (t,a)) (analyticAt_id.prod analyticAt_const)
  apply d.contDiffAt.contDiffWithinAt.congr_of_eventuallyEq _ (e.self_of_nhds m)
  have r : Tendsto (fun t => (t,a)) (𝓝 x) (𝓝 (x,a)) := tendsto_id.prodMk_nhds tendsto_const_nhds
  filter_upwards [(r.eventually e).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t j i
  exact j i

theorem Ready.warp (h : Ready a x) : Half Nodal.atStart x a := by
  rcases h with ⟨rfl,p⟩|i
  · obtain ⟨F,b,e⟩ := Nodal.atStart_local p
    exact ⟨F,b,e.mono fun _ j m => (j m).symm⟩
  have m : 0<x := i.choose_spec.time
  refine ⟨fun z => (shot z.2 z.1).1.1,
    analyticAt_fst.comp (analyticAt_fst.comp (Nodal.propagation i).1),?_⟩
  filter_upwards [(continuous_fst.tendsto (x,a)).eventually (lt_mem_nhds m)] with z e _
  rw [Nodal.atStart,ite_eq_right e.ne']

theorem Ready.warp_pos (h : Ready a x) : 0<Nodal.atStart a x := by
  rcases h with ⟨rfl,p⟩|⟨w,j⟩
  · simp [Nodal.atStart,p.1]
  rw [Nodal.atStart,ite_eq_right j.time.ne',j.shot]
  exact (j.flow _ ⟨j.time,le_rfl⟩).1.1

theorem Ready.raw (h : Ready a x) : Half raw x a := h.warp.next.next

theorem double {l : ℝ → ℝ} (m : 0≤x) (g : AnalyticAt ℝ l x)
    (e : Nodal.atStart a =ᶠ[𝓝[Ici (0:ℝ)] x] l) :
    raw a x=deriv (deriv l) x := by
  have y : inward Nodal.atStart a =ᶠ[𝓝[Ici (0:ℝ)] x] deriv l := by
    filter_upwards [e.derivWithin,g.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with t b c i
    exact b.trans (c.differentiableAt.hasDerivAt.hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Ici _ _ i))
  exact (g.deriv.differentiableAt.hasDerivAt.hasDerivWithinAt.congr_of_eventuallyEq_of_mem y
    (mem_Ici.mpr m)).derivWithin (uniqueDiffOn_Ici _ _ (mem_Ici.mpr m))

theorem raw_axis (p : positive a) : raw a 0=gap a/denom a := by
  obtain ⟨r,_,j⟩ := Match.first p zero_lt_one
  obtain ⟨w,h⟩ := j.2.self_of_nhds
  apply Eq.trans _ (axis_b h)
  apply double le_rfl (position h.germ).1
  filter_upwards [Ico_mem_nhdsGE h.time] with t i
  rcases i.1.eq_or_lt with rfl|l
  · simp [Nodal.atStart,G,h.start,axis]
  rw [Nodal.atStart,ite_eq_right l.ne',(h.shrink l i.2.le).shot]
  rfl

theorem raw_inside (p : Can a x) : raw a x=B (shot a x) := by
  have l := p.choose_spec.time
  have e : Tendsto (fun y => (y,a)) (𝓝[>] x) (𝓝 (x,a)) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds tendsto_const_nhds
  obtain ⟨y,⟨w,h⟩,i⟩ := ((e.eventually (Nodal.propagation p).2).and
    (show ∀ᶠ y in 𝓝[>] x, x<y from self_mem_nhdsWithin)).exists
  have k := h.near (t:=x) ⟨l,i⟩
  rw [(h.shrink l i.le).shot,← (jet_flow k).2.1]
  apply double l.le (position (solution_analytic k)).1
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds l i)] with t j
  rw [Nodal.atStart,ite_eq_right j.1.ne',(h.shrink j.1 j.2.le).shot]
  rfl

#print axioms Ready.raw
#print axioms raw_axis
#print axioms raw_inside
end PC3461.Bifurcation
end
