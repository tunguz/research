import OrderProfile

/- A local analytic extension in the ambient variables (x,g,p,K), even
at both varying ends. Agreement is only required for actual solutions
on their own intervals. -/
open Set Metric Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 500000
noncomputable section
namespace PC3461.Nodal
open AdSResponse AdSSection Match Negative
attribute [local fun_prop] analyticAt_fst analyticAt_snd AnalyticAt.prod

abbrev Frame := ℝ × Triple
abbrev Sample := ℝ × Root

def ambient (p : Sample) : Frame := (p.1,p.2.val)

theorem ambient_cont : Continuous ambient := by unfold ambient; fun_prop

def Fits (f : Root → ℝ → ℝ) (x : ℝ) (u : Root) :=
  ∃ H : Frame → ℝ, AnalyticAt ℝ H (x,u.val) ∧
    ∀ᶠ p : Sample in 𝓝 (x,u), p.1 ∈ segment p.2 → f p.2 p.1=H (ambient p)

variable (u : Root) {x : ℝ}

theorem left_extension : Fits warp 0 u := by
  obtain ⟨F,a,h⟩ := atStart_local (begin_pos u)
  let j : Frame → Input := fun q => (q.1,input q.2)
  have m : AnalyticAt ℝ j (0,u.val) := by unfold j input; fun_prop
  refine ⟨F ∘ j,a.comp (f:=j) m,?_⟩
  have k : ContinuousAt (j ∘ ambient) (0,u) :=
    m.continuousAt.comp (f:=ambient) (x:=(0,u)) ambient_cont.continuousAt
  have b : ContinuousAt (fun p : Sample => extent p.2 - p.1) (0,u) :=
    (continuous_extent.comp continuous_snd).continuousAt.sub continuous_fst.continuousAt
  have l : 0<extent u-(0:ℝ) := by simpa using pos u
  filter_upwards [k.eventually h,b.eventually (lt_mem_nhds l)] with p i hp t
  exact (from_left _ ⟨t.1,sub_pos.mp hp⟩).trans (i t.1).symm

theorem right_extension : Fits warp (extent u) u := by
  obtain ⟨F,a,h⟩ := atStart_local (end_pos u)
  obtain ⟨l,b,d,e,j⟩ := ends u
  let m : Frame → Input := fun q => (l q.2-q.1,b q.2)
  have y : AnalyticAt ℝ m (extent u,u.val) := by unfold m; fun_prop
  have c : m (extent u,u.val) = (0,terminal u) := by
    simp only [m,j.self_of_nhds.1,j.self_of_nhds.2,sub_self]
  rw [← c] at a h
  refine ⟨F ∘ m,a.comp y,?_⟩
  have k : ContinuousAt (m ∘ ambient) (extent u,u) :=
    y.continuousAt.comp (f:=ambient) (x:=(extent u,u)) ambient_cont.continuousAt
  have v : ContinuousAt (@Prod.snd ℝ Root) (extent u,u) := continuous_snd.continuousAt
  have t : ContinuousAt (@Prod.fst ℝ Root) (extent u,u) := continuous_fst.continuousAt
  filter_upwards [k.eventually h,v.eventually j,t.eventually (lt_mem_nhds (pos u))] with p i o w s
  have n : m (ambient p)=(extent p.2-p.1,terminal p.2) := by simp only [m,ambient,o.1,o.2]
  change 0≤(m (ambient p)).1 → _ at i
  simp only [Function.comp_apply,n] at i ⊢
  exact (from_right _ ⟨w,s.2⟩).trans (i (sub_nonneg.mpr s.2)).symm

theorem interior_extension (hx : x ∈ Ioo 0 (extent u)) : Fits warp x u := by
  let j : Frame → Input := fun q => (q.1,input q.2)
  have b := original (a:=input u.val) (prof u).sys (prof u).first (prof u).second rfl
    (prof u).slope hx
  have m : AnalyticAt ℝ j (x,u.val) := by unfold j input; fun_prop
  have y := (propagation b.1).1.comp (f:=j) m
  refine ⟨fun q => (shot (input q.2) q.1).1.1,analyticAt_fst.comp (analyticAt_fst.comp y),?_⟩
  have t : ContinuousAt (@Prod.fst ℝ Root) (x,u) := continuous_fst.continuousAt
  have p : ContinuousAt (fun z : Sample => extent z.2 - z.1) (x,u) :=
    (continuous_extent.comp continuous_snd).continuousAt.sub continuous_fst.continuousAt
  filter_upwards [p.eventually (lt_mem_nhds (sub_pos.mpr hx.2)),
    t.eventually (lt_mem_nhds hx.1)] with z l r _
  rw [from_left z.2 ⟨r.le,sub_pos.mp l⟩,atStart,ite_eq_right r.ne']
  rfl

theorem family (hx : x ∈ segment u) : Fits warp x u := by
  rcases hx.1.eq_or_lt with rfl|l
  · exact left_extension u
  rcases hx.2.eq_or_lt with rfl|r
  · exact right_extension u
  exact interior_extension u ⟨l,r⟩

#print axioms family
end PC3461.Nodal
end
