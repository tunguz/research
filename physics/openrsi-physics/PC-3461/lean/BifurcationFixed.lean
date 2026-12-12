import BifurcationSliceK

/- Every subcritical resonance has a unique additional local arc at
fixed K with a signed analytic inverse coordinate. Both sign sides
occur arbitrarily near each of the two ordered attachments. -/
open Set Metric Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 250000
noncomputable section
namespace PC3461.Bifurcation
open AdSResponse AdSSection Match Negative
attribute [local fun_prop] analyticAt_fst analyticAt_snd AnalyticAt.prod

structure Arc (u : Root) (n : ℕ) (K : ℝ) (A : ℝ → Triple) : Prop where
  analytic : AnalyticAt ℝ A 0
  center : A 0=u.val
  gap_eq : ∀ e, gap (input (A e))=e
  solutions : ∀ᶠ e in 𝓝 (0:ℝ), (A e).2.2=K ∧
    ∃ v : Root, v.val=A e ∧ (Nodal.nonlinear v ↔ e≠0) ∧ (e≠0 → Nodal.order v=n)
  unique : ∀ᶠ v in 𝓝 u, v.val.2.2=K → Nodal.nonlinear v → v.val=A (gap (input v.val))

variable {n : ℕ} {u : Root} {K b t : ℝ} {B : ℝ × ℝ → ℝ} {A : ℝ → Triple}

theorem Branch.arc (s : Branch u n b t B) (i : t ∈ tilts n)
    (p : t≠0) (q : u.val.2.2=K) : ∃ A, Arc u n K A := by
  obtain ⟨L,a,l,j⟩ := s.fixed_spin i p q
  let Z := fun x => (L x,x)
  have c : Z 0=(t,0) := Prod.ext l rfl
  have h : AnalyticAt ℝ Z 0 := a.prod analyticAt_id
  have d : Tendsto Z (𝓝 0) (𝓝 (t,0)) := c ▸ h.continuousAt.tendsto
  refine ⟨family B ∘ Z,?_,?_,fun _ => param_gap _ _ _,?_,?_⟩
  · have e := s.parametrization.1
    rw [← c] at e
    exact e.comp h
  · rw [Function.comp_apply,c,s.parametrization.2]
  · filter_upwards [d.eventually s.solutions,d.eventually j] with x y w
    obtain ⟨v,e,_,_,k,r,_⟩ := y.2
    exact ⟨w.mpr rfl,v,e,k,r⟩
  have f := s.inverse.1.continuousAt.tendsto
  rw [s.inverse.2] at f
  have r : Tendsto (fun z => (coords z).2) (𝓝 u.val) (𝓝 (t,0)) :=
    continuous_snd.continuousAt.tendsto.comp f
  have e : Tendsto (Subtype.val : Root → Triple) (𝓝 u) (𝓝 u.val) :=
    continuous_subtype_val.tendsto _
  filter_upwards [e.eventually s.original,e.eventually (r.eventually j)] with v k g
  intro o y
  have m : (coords v.val).2.2≠0 := sub_ne_zero.mpr y
  have z := (k.2.mp v.property).resolve_left m
  have w : family B (coords v.val).2=v.val := by
    rw [family,← z]
    exact k.1
  have l' := g.mp ((congrArg (fun x : Triple => x.2.2) w).trans o)
  have v' : (coords v.val).2=Z (gap (input v.val)) := Prod.ext l' rfl
  exact w.symm.trans (congrArg (family B) v')

theorem fixed_arc (h : u ∈ fiber n K) (q : K<Sturm.level n) : ∃ A, Arc u n K A := by
  obtain ⟨y,e,l⟩ := fiber_iff.mp h
  have p : y.val≠0 := mt (spinAt_max y.property).2.mpr (l.trans_ne q.ne)
  obtain ⟨B,s⟩ := (in_graph y.property).1.branch (u:=u)
    (congrArg Subtype.val e.symm) h.2.1
  exact s.arc y.property p h.2.2

theorem Arc.injective (a : Arc u n K A) : Function.Injective A :=
  Function.LeftInverse.injective (show Function.LeftInverse (gap ∘ input) A from a.gap_eq)

theorem Arc.signs (a : Arc u n K A) (U : Set Root) (j : U ∈ 𝓝 u) :
    ∀ᶠ e in 𝓝 (0:ℝ), e≠0 → ∃ v ∈ U, Nodal.nonlinear v ∧ Nodal.order v=n ∧
      v.val.2.2=K ∧ gap (input v.val)=e := by
  obtain ⟨W,c,k⟩ := (mem_nhds_subtype roots u U).mp j
  have h := a.analytic.continuousAt.tendsto
  rw [a.center] at h
  filter_upwards [h.eventually c,a.solutions] with e w t p
  obtain ⟨v,l,d,r⟩ := t.2
  have i : v.val ∈ W := by rw [l]; exact w
  exact ⟨v,k i,d.mpr p,r p,by rw [l]; exact t.1,by rw [l]; exact a.gap_eq e⟩

theorem Arc.both (a : Arc u n K A) (U : Set Root) (j : U ∈ 𝓝 u) :
    ∃ δ : ℝ, 0<δ ∧ ∀ e ∈ Ioo (-δ) δ, e≠0 → ∃ v ∈ U, Nodal.nonlinear v ∧
      Nodal.order v=n ∧ v.val.2.2=K ∧ gap (input v.val)=e := by
  obtain ⟨δ,p,k⟩ := Metric.eventually_nhds_iff.mp (a.signs U j)
  exact ⟨δ,p,fun e l => k (by rw [Real.dist_eq,sub_zero]; exact abs_lt.mpr l)⟩

theorem every_large_order (p : 0<K) (q : K<32/729) :
    ∀ᶠ n : ℕ in atTop, (∃ u, u≠swap u ∧ fiber n K={u,swap u}) ∧
      ∀ u ∈ fiber n K, ∃ A, Arc u n K A := by
  filter_upwards [levels.2.2.eventually (lt_mem_nhds q)] with n i
  exact ⟨fiber_pair p i,fun _ h => fixed_arc h i⟩

theorem infinite_orders (p : 0<K) (q : K<32/729) :
    ∀ᶠ n : ℕ in atTop, ∃ δ : ℝ, 0<δ ∧ ∀ e ∈ Ioo (-δ) δ, e≠0 →
      ∃ v : Root, Nodal.nonlinear v ∧ Nodal.order v=n ∧ v.val.2.2=K ∧ gap (input v.val)=e := by
  filter_upwards [every_large_order p q] with n i
  obtain ⟨u,_,l⟩ := i.1
  obtain ⟨_,a⟩ := i.2 u (by rw [l]; exact mem_insert _ _)
  simpa only [mem_univ,true_and] using a.both univ univ_mem

#print axioms fixed_arc
#print axioms Arc.both
#print axioms every_large_order
#print axioms infinite_orders
end PC3461.Bifurcation
end
