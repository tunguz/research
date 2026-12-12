import SturmOrdering

/- The resonance set of a fixed order is a single analytic graph on
an open set of tilts. Its restriction to any compact rectangle inside
the regular Kerr region is closed, using the local extension of the
nodal order to all regular accumulation points. -/
open Set Metric Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 250000
noncomputable section
namespace PC3461.Bifurcation
open AdSResponse AdSSection Match Negative
attribute [local fun_prop] analyticAt_fst analyticAt_snd AnalyticAt.prod

def tilts (n : ℕ) := {t : ℝ | ∃ b, Resonance b t n}
open Classical in
def graph (n : ℕ) (t : ℝ) := if h : t ∈ tilts n then h.choose else 0
def level (n : ℕ) := {u : Root | u ∈ Nodal.regularClosure ∧ Nodal.index u=n}

variable {b t x : ℝ} {u : Root} {n : ℕ}

theorem in_graph (v : t ∈ tilts n) : Resonance (graph n t) t n := by
  rw [graph,dite_eq_left v]
  exact v.choose_spec

theorem Resonance.graph (a : Resonance b t n) : Bifurcation.graph n t=b :=
  (in_graph (t:=t) (n:=n) ⟨b,a⟩).single a rfl

theorem Resonance.analytic (a : Resonance b t n) :
    AnalyticAt ℝ (Bifurcation.graph n) t ∧ ∀ᶠ y in 𝓝 t, y ∈ tilts n := by
  obtain ⟨p,w,e,z⟩ := a
  obtain ⟨B,l⟩ := p.branch e z
  have c : AnalyticAt ℝ (fun y => B (y,0)) t := l.analytic.comp (f:=fun y => (y,0)) (by fun_prop)
  have q : Tendsto (fun y => (y,(0:ℝ))) (𝓝 t) (𝓝 (t,0)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  have d := c.continuousAt.tendsto.prodMk_nhds (show Tendsto (fun y => y) (𝓝 t) (𝓝 t) from tendsto_id)
  rw [l.center] at d
  have r : ∀ᶠ y in 𝓝 t, Resonance (B (y,0)) y n := by
    filter_upwards [q.eventually l.solutions,d.eventually p.near] with y i j
    obtain ⟨v,k,_,_,_,_,g⟩ := i.2
    exact ⟨j,v,k,g rfl⟩
  exact ⟨c.congr (r.mono fun _ i => i.graph.symm),r.mono fun _ i => ⟨_,i⟩⟩

theorem tilts_open (n : ℕ) : IsOpen (tilts n) :=
  isOpen_iff_mem_nhds.mpr fun _ v => (in_graph v).analytic.2

theorem closed_level (n : ℕ) : IsClosed (level n) := by
  apply isOpen_compl_iff.mp
  apply isOpen_iff_mem_nhds.mpr
  intro u i
  by_cases e : u ∈ Nodal.regularClosure
  · filter_upwards [Nodal.index_near e] with v q h
    exact i ⟨e,(q h.1).symm.trans h.2⟩
  have c : IsClosed Nodal.regularClosure := isClosed_closure
  filter_upwards [c.isOpen_compl.eventually_mem e] with v q h
  exact q h.1

theorem resonance_iff (h : Region b t) (v : u.val=param b t 0) :
    Resonance b t n ↔ u ∈ level n := by
  constructor
  · rintro ⟨_,y,e,d⟩
    have w : y=u := Subtype.ext (e.trans v.symm)
    subst y
    have k := (h.exact_resonance v).mpr (h.resonance v d)
    exact ⟨k,h.unique v (Nodal.limit_obstruction k).1 d⟩
  rintro ⟨c,i⟩
  exact ⟨h,u,v,i ▸ (Nodal.limit_obstruction c).1⟩

theorem compact_tilts {K : Set (ℝ × ℝ)} (k : IsCompact K) (n : ℕ)
    (p : ∀ z ∈ K, Region z.1 z.2) :
    IsCompact {t | ∃ b : ℝ, (b,t) ∈ K ∧ Resonance b t n} := by
  let := isCompact_iff_compactSpace.mp k
  let F : K → Root := fun z => ⟨param z.val.1 z.val.2 0,(p _ z.property).root_mem⟩
  have c : Continuous F := by
    unfold F
    apply Continuous.subtype_mk
    unfold param spin nearP nearG mid Nodal.kerr
    fun_prop
  have m : IsCompact (F ⁻¹' level n) := ((closed_level n).preimage c).isCompact
  let f := fun z : K => z.val.2
  have e : f '' (F ⁻¹' level n)={t | ∃ b : ℝ, (b,t) ∈ K ∧ Resonance b t n} := by
    ext y
    constructor
    · rintro ⟨z,i,rfl⟩
      exact ⟨_,z.property,(resonance_iff (p _ z.property) (u:=F z) rfl).mpr i⟩
    rintro ⟨b,i,w⟩
    exact ⟨⟨_,i⟩,(resonance_iff (p _ i) (u:=F ⟨_,i⟩) rfl).mp w,rfl⟩
  rw [← e]
  exact m.image (by unfold f; fun_prop)

#print axioms Resonance.analytic
#print axioms compact_tilts
end PC3461.Bifurcation
end
