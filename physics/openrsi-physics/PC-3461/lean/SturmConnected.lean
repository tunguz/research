import SturmContinuation

/- Global continuation back to the homogeneous seed. Strict ordering
and the homogeneous lower bound confine each lifted interval to a
compact rectangle in the regular region. This also proves nesting of
the tilt domains for successively higher orders. -/
open Set Metric Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 250000
noncomputable section
namespace PC3461.Bifurcation
open AdSResponse AdSSection Match Negative
attribute [local fun_prop] analyticAt_fst analyticAt_snd AnalyticAt.prod

variable {b c t u : ℝ} {m n : ℕ}

theorem Region.rectangle (h : Region b t) (p : 0<c) (l : c≤b) (a : |u| ≤ |t|) :
    Region c u := by
  refine ⟨p,a.trans_lt h.small,?_⟩
  have k := h.width
  rw [abs_mul,abs_of_pos p]
  rw [abs_mul,abs_of_pos h.pos] at k
  exact (mul_le_mul l a (abs_nonneg u) h.pos.le).trans_lt
    (k.trans_le (by unfold mid; linarith))

theorem Resonance.interval (v : Resonance b t m) (n : ℕ)
    (limit : ∀ c u, Resonance c u n → |u| ≤ |t| → c≤b) :
    Icc (-|t|) |t| ⊆ tilts n := by
  let J := Icc (-|t|) |t|
  let K := Icc (1-3*Sturm.mass n) b ×ˢ J
  have p : ∀ z ∈ K, Region z.1 z.2 := fun z i =>
    v.1.rectangle ((homogeneous n).1.pos.trans_le i.1.1) i.1.2 (abs_le.mpr i.2)
  let S := {y | ∃ a : ℝ, (a,y) ∈ K ∧ Resonance a y n}
  have c : IsClosed S := (compact_tilts (isCompact_Icc.prod isCompact_Icc) n p).isClosed
  have e : S ⊆ tilts n := by
    rintro _ ⟨_,_,h⟩
    exact ⟨_,h⟩
  have j : J ∩ tilts n ⊆ S := by
    rintro y ⟨i,h⟩
    obtain ⟨a,l⟩ := h
    exact ⟨a,⟨⟨l.bound,limit a y l (abs_le.mpr i)⟩,i⟩,l⟩
  have w : J ⊆ tilts n ∪ Sᶜ := fun _ _ => or_iff_not_imp_right.mpr (fun a => e (not_not.mp a))
  have z : (J ∩ tilts n).Nonempty :=
    ⟨0,abs_le.mp (by rw [abs_zero]; exact abs_nonneg _),_,homogeneous n⟩
  intro y i
  by_contra o
  obtain ⟨x,l,g,r⟩ := isPreconnected_Icc _ _ (tilts_open n) c.isOpen_compl w z
    ⟨y,i,fun k => o (e k)⟩
  exact r (j ⟨l,g⟩)

theorem lower_tilt (a : t ∈ tilts n) (l : |u| ≤ |t|) : u ∈ tilts n :=
  (in_graph a).interval n (fun _ _ p e => p.mono (in_graph a) e) (abs_le.mp l)

theorem nested (l : m ≤ n) : tilts m ⊆ tilts n := by
  rcases l.eq_or_lt with rfl|h
  · exact Subset.rfl
  intro t i
  have k (c u : ℝ) (p : Resonance c u n) (e : |u| ≤ |t|) : c≤graph m t := by
    have v := in_graph (lower_tilt i e)
    exact (v.ordered p h).le.trans (v.mono (in_graph i) e)
  exact (in_graph i).interval n k (abs_le.mp le_rfl)

theorem tilts_connected (n : ℕ) : IsConnected (tilts n) := by
  refine ⟨⟨0,_,homogeneous n⟩,isPreconnected_iff_ordConnected.mpr ⟨?_⟩⟩
  intro x i y j z k
  rcases le_total z 0 with h|h
  · exact lower_tilt i (by rw [abs_of_nonpos h,abs_of_nonpos (k.1.trans h)]; linarith [k.1])
  exact lower_tilt j (by rw [abs_of_nonneg h,abs_of_nonneg (h.trans k.2)]; exact k.2)

theorem even (a : t ∈ tilts n) : graph n (-t)=graph n t :=
  (in_graph (lower_tilt a (abs_neg t).le)).single (in_graph a) (abs_neg t)

def attached (n : ℕ) (y : tilts n) : Root :=
  ⟨param (graph n y.val) y.val 0,(in_graph y.property).1.root_mem⟩

theorem attached_continuous (n : ℕ) : Continuous (attached n) := by
  unfold attached
  apply Continuous.subtype_mk
  have d : Continuous (fun y : tilts n => graph n y.val) :=
    continuous_iff_continuousAt.mpr (fun y =>
      (in_graph y.property).analytic.1.continuousAt.comp (f:=Subtype.val) continuous_subtype_val.continuousAt)
  unfold param spin nearP nearG mid Nodal.kerr
  fun_prop

theorem attached_range (n : ℕ) :
    range (attached n)={u : Root | ¬Nodal.nonlinear u ∧ Nodal.Resonant u n} := by
  ext v
  constructor
  · rintro ⟨y,rfl⟩
    have a := in_graph y.property
    obtain ⟨w,e,z⟩ := a.2
    have i : attached n y=w := Subtype.ext e.symm
    refine ⟨?_,by rw [i]; exact z⟩
    intro h
    exact h (add_zero _)
  rintro ⟨h,r⟩
  obtain ⟨l,e⟩ := kerr_coords h
  have j : Resonance (coords v.val).1 (coords v.val).2.1 n := ⟨l,v,e,r⟩
  exact ⟨⟨_,_,j⟩,Subtype.ext (by change param (graph n _) _ 0=v.val; rw [j.graph]; exact e.symm)⟩

theorem connected (n : ℕ) :
    IsConnected {u : Root | ¬Nodal.nonlinear u ∧ Nodal.Resonant u n} := by
  let := isConnected_iff_connectedSpace.mp (tilts_connected n)
  rw [← attached_range]
  exact isConnected_range (attached_continuous n)

#print axioms nested
#print axioms tilts_connected
#print axioms connected
end PC3461.Bifurcation
end
