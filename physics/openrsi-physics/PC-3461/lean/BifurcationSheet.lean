import BifurcationResonance

/- Exact local branch at each regular-wave match. The analytic graph is
defined on both signs of the initial defect and also traces every
nearby resonance on the Kerr locus. -/
open Set Metric Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 250000
noncomputable section
namespace PC3461.Bifurcation
open AdSResponse AdSSection Match Negative
attribute [local fun_prop] analyticAt_fst analyticAt_snd AnalyticAt.prod

structure Sheet (b t : ℝ) (B : ℝ × ℝ → ℝ) : Prop where
  analytic : AnalyticAt ℝ B (t,0)
  center : B (t,0)=b
  exact : ∀ᶠ z : Triple in 𝓝 (b,t,0), Region z.1 z.2.1 ∧
    (param z.1 z.2.1 z.2.2 ∈ roots ↔ z.2.2=0 ∨ z.1=B z.2)
  trace : ∀ᶠ y : ℝ × ℝ in 𝓝 (b,t), wr y.1 y.2 0=0 ↔ y.1=B (y.2,0)

variable {b t : ℝ} {i : Index} {u : Root} {n : ℕ} {B : ℝ × ℝ → ℝ}

theorem Region.chart (h : Region b t) : ∃ i, Chart i (param b t 0) := by
  apply Bifurcation.chart
  rw [Kerr_input]
  exact h.affine _

theorem Region.root_mem (h : Region b t) : param b t 0 ∈ Match.roots := by
  obtain ⟨i,s⟩ := h.chart
  exact s.near.self_of_nhds.2.2.mpr (Or.inl (param_gap _ _ _))

theorem Region.wr_iff (h : Region b t)
    (s : Exact i (param b t 0)) (d : Decodes i (param b t 0)) :
    wr b t 0=0 ↔ determinant i (param b t 0)=0 := by
  obtain ⟨p,e⟩ := h.decode_factor s.1 d (show (0:ℝ) ∈ Global.J by unfold Global.J; norm_num)
  rw [e,mul_eq_zero,or_iff_right p.ne']

theorem Region.sheet (h : Region b t) (r : wr b t 0=0) : ∃ B, Sheet b t B := by
  obtain ⟨i,s⟩ := h.chart
  obtain ⟨v,w,_⟩ := s.near.self_of_nhds
  have z := (h.wr_iff v w).mp r
  have j := coordinates_analytic b t 0
  let F := fun z : Triple => determinant i (param z.1 z.2.1 z.2.2)
  let L := fun y : Nodal.Frame => (y.1,y.2.1,y.2.2.1)
  have a : AnalyticAt ℝ F (b,t,0) := s.analytic.comp (x:=(b,t,0))
    (f:=fun z : Triple => param z.1 z.2.1 z.2.2) j
  obtain ⟨A,m,c,g⟩ := Nodal.shifted (b:=(t,0,0)) (t:=b) (F:=F ∘ L)
    (a.comp (f:=L) (by unfold L; fun_prop)) z (transversality h s z)
  let V := fun z : ℝ × ℝ => (z.1,z.2,(0:ℝ))
  let B := A ∘ V
  have k : ∀ᶠ z : Triple in 𝓝 (b,t,0), Region z.1 z.2.1 ∧
      Exact i (param z.1 z.2.1 z.2.2) ∧ Decodes i (param z.1 z.2.1 z.2.2) ∧
      (F z=0 ↔ z.1=B z.2) ∧
      (param z.1 z.2.1 z.2.2 ∈ roots ↔ z.2.2=0 ∨ z.1=B z.2) := by
    have q : Tendsto (fun z : Triple => (z.1,V z.2)) (𝓝 (b,t,0)) (𝓝 (b,t,0,0)) :=
      (show Continuous (fun z : Triple => (z.1,V z.2)) by unfold V; fun_prop).tendsto _
    have l : Tendsto (fun z : Triple => (z.1,z.2.1)) (𝓝 (b,t,0)) (𝓝 (b,t)) :=
      (show Continuous (fun z : Triple => (z.1,z.2.1)) by fun_prop).tendsto _
    filter_upwards [q.eventually g,j.continuousAt.eventually s.near,l.eventually h.near]
      with y u' m' h'
    have e : F y=0 ↔ y.1=B y.2 := u'
    refine ⟨h',m'.1,m'.2.1,e,?_⟩
    rw [m'.2.2,param_gap,← e]
  refine ⟨B,m.comp (f:=V) (by unfold V; fun_prop),c,
    k.mono (fun _ t' => ⟨t'.1,t'.2.2.2.2⟩),?_⟩
  have l : Tendsto (fun y : ℝ × ℝ => (y.1,y.2,(0:ℝ))) (𝓝 (b,t)) (𝓝 (b,t,0)) :=
    (show Continuous (fun y : ℝ × ℝ => (y.1,y.2,(0:ℝ))) by fun_prop).tendsto _
  filter_upwards [l.eventually k] with y e
  exact (e.1.wr_iff e.2.1 e.2.2.1).trans e.2.2.2.1

def family (B : ℝ × ℝ → ℝ) (y : ℝ × ℝ) := param (B y) y.1 y.2

theorem Sheet.data (s : Sheet b t B) :
    AnalyticAt ℝ (family B) (t,0) ∧ family B (t,0)=param b t 0 ∧
      ∀ᶠ y in 𝓝 (t,(0:ℝ)), family B y ∈ roots ∧
        (∀ v : Root, v.val=family B y → (Nodal.nonlinear v ↔ y.2≠0)) := by
  have l := s.analytic.prod analyticAt_id
  have a := coordinates_analytic b t 0
  rw [← s.center] at a
  refine ⟨a.comp (f:=fun y => (B y,y)) l,by rw [family,s.center],?_⟩
  have q := s.exact
  rw [← s.center] at q
  filter_upwards [l.continuousAt.eventually q] with y i
  refine ⟨i.2.mpr (Or.inr rfl),?_⟩
  intro v e
  change v.val.2.2≠Nodal.kerr v.val.1 v.val.2.1 ↔ _
  rw [e,← sub_ne_zero]
  change gap (input (param (B y) y.1 y.2))≠0 ↔ _
  rw [param_gap]

theorem Sheet.closure (s : Sheet b t B) (v : u.val=param b t 0) : u ∈ Nodal.regularClosure := by
  obtain ⟨a,e,d⟩ := s.data
  have l : Tendsto (fun y => (t,y)) (𝓝[≠] (0:ℝ)) (𝓝 (t,0)) :=
    tendsto_const_nhds.prodMk_nhds (tendsto_id.mono_left nhdsWithin_le_nhds)
  apply closure_subtype.mpr
  rw [v,← e]
  apply mem_closure_of_tendsto (a.continuousAt.tendsto.comp l)
  filter_upwards [l.eventually d,self_mem_nhdsWithin] with y i j
  exact ⟨⟨_,i.1⟩,(i.2 _ rfl).mpr j,rfl⟩

theorem Region.exact_resonance (h : Region b t) (v : u.val=param b t 0) :
    u ∈ Nodal.regularClosure ↔ wr b t 0=0 := by
  refine ⟨fun d => h.resonance v (Nodal.limit_obstruction d).1,?_⟩
  intro z
  obtain ⟨_,s⟩ := h.sheet z
  exact s.closure v

#print axioms Region.sheet
#print axioms Sheet.closure
#print axioms Region.exact_resonance
end PC3461.Bifurcation
end
