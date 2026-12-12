import BifurcationTopology

/- All position variables of the regular shot have joint analytic
extensions in physical position and the three shooting variables.
The end charts account for the moving upper endpoint. -/
open Set Metric Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 250000
noncomputable section
namespace PC3461.Bifurcation
open AdSResponse AdSSection Match Negative
attribute [local fun_prop] analyticAt_fst analyticAt_snd AnalyticAt.prod
open Nodal

namespace Positions

def reached (a : Data) (x : ℝ) := if x=0 then axis a else shot a x

structure Select (π : S → ℝ) (f : Root → ℝ → ℝ) : Prop where
  analytic : ∀ q, AnalyticAt ℝ π q
  left : ∀ u, f u 0=π (axis (input u.val))
  right : ∀ u, f u (extent u)=π (axis (terminal u))
  point : ∀ u x, f u x=π (state (prof u).g (prof u).p (prof u).q x)
  flip : ∀ q, π (rev q)=π q

variable {a : Data} {x : ℝ} {f : Root → ℝ → ℝ} {π : S → ℝ}

theorem Select.half (e : Select π f) (j : Ready a x) :
    Half (fun b y => π (reached b y)) x a := by
  rcases j with ⟨rfl,p⟩|m
  · obtain ⟨F,ε,h,d⟩ := start p
    have c := (d a (mem_ball_self h)).2.2.1 0 ⟨neg_lt_zero.mpr h,h⟩
    refine ⟨π ∘ F,(e.analytic _).comp c,?_⟩
    filter_upwards [ball_mem_nhds ((0:ℝ),a) h] with z i v
    rw [mem_ball,Prod.dist_eq,max_lt_iff] at i
    obtain ⟨k,_,_,l⟩ := d z.2 i.2
    rcases v.eq_or_lt with r|t
    · have y : z=(0,z.2) := Prod.ext r.symm rfl
      simp only [Function.comp_apply,reached,← r]
      exact congrArg π (k.symm.trans (congrArg F y.symm))
    have g : z.1<ε := by simpa [Real.dist_eq,abs_of_pos t] using i.1
    simp only [Function.comp_apply,reached,ite_eq_right t.ne',(l _ ⟨t,g⟩).shot]
  have p := (propagation m).1
  refine ⟨_,(e.analytic _).comp (f:=fun z : Input => shot z.2 z.1) p,?_⟩
  filter_upwards [(continuous_fst.tendsto (x,a)).eventually (lt_mem_nhds m.choose_spec.time)]
    with z i _
  rw [reached,ite_eq_right i.ne']
  rfl

theorem Select.near (e : Select π f) (u : Root) (i : x ∈ Ico 0 (extent u)) :
    Ready (input u.val) x ∧ f u x=π (reached (input u.val) x) := by
  rcases i.1.eq_or_lt with rfl|p
  · exact ⟨Or.inl ⟨rfl,begin_pos u⟩,by rw [reached,ite_eq_left rfl,e.left]⟩
  obtain ⟨o,k⟩ := original (a:=input u.val) (prof u).sys (prof u).first (prof u).second rfl
    (prof u).slope ⟨p,i.2⟩
  exact ⟨Or.inr o,by rw [reached,ite_eq_right p.ne',k,e.point]⟩

theorem Select.far (e : Select π f) (u : Root) (i : x ∈ Ioc 0 (extent u)) :
    f u x=π (reached (terminal u) (extent u-x)) := by
  rcases i.2.eq_or_lt with r|l
  · rw [r,sub_self,reached,ite_eq_left rfl,e.right]
  have q := both (a:=input u.val) (prof u).sys (prof u).first (prof u).second rfl (prof u).slope
  rw [(e.near _ ⟨i.1.le,l⟩).2,reached,reached,ite_eq_right i.1.ne',
    ite_eq_right (sub_pos.mpr l).ne',(q.2 x ⟨i.1,l⟩).2.2,e.flip]
  rfl

theorem Select.family (e : Select π f) (u : Root) (i : x ∈ segment u) : Fits f x u := by
  rcases i.2.lt_or_eq with l|rfl
  · obtain ⟨F,a,r⟩ := e.half (e.near u ⟨i.1,l⟩).1
    let j : Frame → Input := fun q => (q.1,input q.2)
    have m : AnalyticAt ℝ j (x,u.val) := by unfold j input; fun_prop
    refine ⟨F ∘ j,a.comp (f:=j) m,?_⟩
    have k : ContinuousAt (j ∘ ambient) (x,u) :=
      m.continuousAt.comp (f:=ambient) (x:=(x,u)) ambient_cont.continuousAt
    have b : ContinuousAt (fun p : Sample => extent p.2-p.1) (x,u) :=
      (continuous_extent.comp continuous_snd).continuousAt.sub continuous_fst.continuousAt
    filter_upwards [k.eventually r,b.eventually (lt_mem_nhds (sub_pos.mpr l))] with p v w t
    exact (e.near _ ⟨t.1,sub_pos.mp w⟩).2.trans (v t.1)
  obtain ⟨F,a,h⟩ := e.half (show Ready (terminal u) 0 from Or.inl ⟨rfl,end_pos u⟩)
  obtain ⟨l,b,d,e',j⟩ := ends u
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
  filter_upwards [k.eventually h,v.eventually j,t.eventually (lt_mem_nhds (pos u))] with p r o w s
  have n : m (ambient p)=(extent p.2-p.1,terminal p.2) := by simp only [m,ambient,o.1,o.2]
  change 0≤(m (ambient p)).1 → _ at r
  simp only [Function.comp_apply,n] at r ⊢
  exact (e.far _ ⟨w,s.2⟩).trans (r (sub_nonneg.mpr s.2))

theorem p_family (u : Root) (i : x ∈ segment u) : Fits (fun v => (prof v).p) x u := by
  have a : Select (fun z => z.1.2.1) (fun v => (prof v).p) :=
    ⟨fun _ => by fun_prop,fun v => (prof v).second,fun _ => rfl,fun _ _ => rfl,fun _ => rfl⟩
  exact a.family u i

theorem q_family (u : Root) (i : x ∈ segment u) : Fits Nodal.area x u := by
  have a : Select (fun z => z.1.2.2.2) Nodal.area :=
    ⟨fun _ => by fun_prop,fun v => (prof v).sys.qa,fun v => (prof v).sys.qb,
      fun _ _ => rfl,fun _ => rfl⟩
  exact a.family u i

#print axioms p_family
#print axioms q_family
end Positions
end PC3461.Bifurcation
end
