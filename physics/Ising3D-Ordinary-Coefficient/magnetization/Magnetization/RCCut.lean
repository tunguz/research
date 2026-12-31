import Magnetization.RCBase
import Magnetization.RCCutPadding

/-!
# Cutting integer currents at the boundary of a component

A current with no occupied crossing edge splits uniquely into currents on
the two induced subgraphs. We keep an arbitrary event of the internal graph,
including the case where it is the union of two distinct currents.
-/

namespace Magnetization.RC

open Ising3D Finset Classical

noncomputable section

variable {V : Type}

theorem inner_sub (E : Finset (Sym2 V)) (S : Finset V) : inner E S ⊆ E :=
  filter_subset _ _

theorem outer_sub (E : Finset (Sym2 V)) (S : Finset V) : outer E S ⊆ E :=
  filter_subset _ _

theorem sides_disjoint (E : Finset (Sym2 V)) (S : Finset V) :
    Disjoint (inner E S) (outer E S) := by
  apply disjoint_left.mpr
  intro e
  induction e using Sym2.ind with
  | _ x y =>
    intro hi ho
    exact (mem_filter.mp ho).2 x (Sym2.mem_mk_left x y)
      ((mem_filter.mp hi).2 x (Sym2.mem_mk_left x y))

theorem closed_sup (S : Finset V) (G H : SimpleGraph V) :
    closed S (G ⊔ H) ↔ closed S G ∧ closed S H := by
  constructor
  · exact fun h => ⟨fun x y he => h x y (Or.inl he), fun x y he => h x y (Or.inr he)⟩
  · rintro ⟨hG, hH⟩ x y (h|h)
    · exact hG x y h
    · exact hH x y h

theorem internal_sup (S : Finset V) (G H : SimpleGraph V) :
    internal S (G ⊔ H) = internal S G ⊔ internal S H := by
  unfold internal
  rw [inf_sup_right]

variable [DecidableEq V] (E : Finset (Sym2 V)) (S : Finset V)

/-- Join currents on the two sides by assigning zero on all crossing edges. -/
def cutJoin : ((inner E S → ℕ) × (outer E S → ℕ)) ↪ (E → ℕ) where
  toFun p := pad _ E p.1 + pad _ E p.2
  inj' p q h := by
    apply Prod.ext
    · funext e
      have he : (edgeIn (inner_sub E S) e).val ∉ outer E S :=
        disjoint_left.mp (sides_disjoint E S) e.property
      have ht := congrFun h (edgeIn (inner_sub E S) e)
      simpa only [Pi.add_apply, pad_zero _ _ he, pad_apply, add_zero] using ht
    · funext e
      have he : (edgeIn (outer_sub E S) e).val ∉ inner E S :=
        disjoint_right.mp (sides_disjoint E S) e.property
      have ht := congrFun h (edgeIn (outer_sub E S) e)
      simpa only [Pi.add_apply, pad_zero _ _ he, pad_apply, zero_add] using ht

theorem cutJoin_weight (J : Sym2 V → ℝ) (p : (inner E S → ℕ) × (outer E S → ℕ)) :
    currentWeight E J (cutJoin E S p) =
      currentWeight (inner E S) J p.1 * currentWeight (outer E S) J p.2 :=
  pad_weight_add (inner_sub E S) (outer_sub E S) (sides_disjoint E S) J p.1 p.2

theorem cutJoin_sources (p : (inner E S → ℕ) × (outer E S → ℕ))
    (I O : Set V) (hI : I ⊆ S) (hO : ∀ x ∈ O, x ∉ S) :
    currentSources E (cutJoin E S p) = I ∪ O ↔
      currentSources (inner E S) p.1 = I ∧ currentSources (outer E S) p.2 = O := by
  have hi : ∀ x ∈ currentSources (inner E S) p.1, x ∈ S :=
    fun _ hx => sources_supported (P := fun x => x ∈ S) p.1
      (fun _ h => (mem_filter.mp h).2) hx
  have ho : ∀ x ∈ currentSources (outer E S) p.2, x ∉ S :=
    fun _ hx => sources_supported (P := fun x => x ∉ S) p.2
      (fun _ h => (mem_filter.mp h).2) hx
  change currentSources E (pad _ E p.1 + pad _ E p.2) = I ∪ O ↔ _
  rw [currentSources_add, pad_sources (inner_sub E S), pad_sources (outer_sub E S)]
  simp only [Set.ext_iff, Set.mem_symmDiff, Set.mem_union, ← forall_and]
  apply forall_congr'
  intro x
  by_cases hx : x ∈ S
  · have hn : x ∉ currentSources (outer E S) p.2 := fun h => ho x h hx
    have hn' : x ∉ O := fun h => hO x h hx
    simp [hn, hn']
  · have hn : x ∉ currentSources (inner E S) p.1 := fun h => hx (hi x h)
    have hn' : x ∉ I := fun h => hx (hI h)
    simp [hn, hn']

theorem cutJoin_graph (p : (inner E S → ℕ) × (outer E S → ℕ)) :
    currentGraph E (cutJoin E S p) =
      currentGraph (inner E S) p.1 ⊔ currentGraph (outer E S) p.2 := by
  change currentGraph E (pad _ E p.1 + pad _ E p.2) = _
  rw [graph_add, pad_graph (inner_sub E S), pad_graph (outer_sub E S)]

theorem cutJoin_closed (p : (inner E S → ℕ) × (outer E S → ℕ)) :
    closed S (currentGraph E (cutJoin E S p)) := by
  rw [cutJoin_graph, closed_sup]
  constructor
  · intro x y he
    obtain ⟨⟨h, _⟩, _⟩ := (SimpleGraph.fromEdgeSet_adj _).mp he
    exact iff_of_true ((mem_filter.mp h).2 x (Sym2.mem_mk_left _ _))
      ((mem_filter.mp h).2 y (Sym2.mem_mk_right _ _))
  · intro x y he
    obtain ⟨⟨h, _⟩, _⟩ := (SimpleGraph.fromEdgeSet_adj _).mp he
    exact iff_of_false ((mem_filter.mp h).2 x (Sym2.mem_mk_left _ _))
      ((mem_filter.mp h).2 y (Sym2.mem_mk_right _ _))

theorem cutJoin_internal (p : (inner E S → ℕ) × (outer E S → ℕ)) :
    internal S (currentGraph E (cutJoin E S p)) = currentGraph (inner E S) p.1 := by
  rw [cutJoin_graph]
  ext x y
  rw [internal, SimpleGraph.inf_adj, SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj]
  constructor
  · rintro ⟨h|h, hi, _⟩
    · exact h
    · obtain ⟨⟨h, _⟩, _⟩ := (SimpleGraph.fromEdgeSet_adj _).mp h
      exact ((mem_filter.mp h).2 x (Sym2.mem_mk_left _ _) (hi x (Sym2.mem_mk_left _ _))).elim
  · intro h
    refine ⟨Or.inl h, ?_, h.ne⟩
    obtain ⟨⟨he, _⟩, _⟩ := (SimpleGraph.fromEdgeSet_adj _).mp h
    exact (mem_filter.mp he).2

theorem cutJoin_range (n : E → ℕ) (hc : closed S (currentGraph E n)) :
    n ∈ Set.range (cutJoin E S) := by
  refine ⟨(n ∘ edgeIn (inner_sub E S), n ∘ edgeIn (outer_sub E S)), ?_⟩
  funext e
  change pad (inner E S) E (n ∘ edgeIn (inner_sub E S)) e +
    pad (outer E S) E (n ∘ edgeIn (outer_sub E S)) e = n e
  by_cases hi : e.val ∈ inner E S
  · rw [pad_zero _ e (disjoint_left.mp (sides_disjoint E S) hi), add_zero,
      pad, dite_eq_left hi]
    rfl
  by_cases ho : e.val ∈ outer E S
  · rw [pad_zero _ e hi, zero_add, pad, dite_eq_left ho]
    rfl
  rw [pad_zero _ e hi, pad_zero _ e ho, add_zero]
  by_contra hn
  have hn' : 0 < n e := Nat.pos_of_ne_zero (Ne.symm hn)
  obtain ⟨e, he⟩ := e
  induction e using Sym2.ind with
  | _ x y =>
    have hs : x ∈ S ↔ y ∈ S := by
      by_cases hxy : x = y
      · rw [hxy]
      · exact hc x y ((SimpleGraph.fromEdgeSet_adj _).mpr ⟨⟨he, hn'⟩, hxy⟩)
    by_cases hx : x ∈ S
    · apply hi
      refine mem_filter.mpr ⟨he, ?_⟩
      intro z hz
      rcases Sym2.mem_iff.mp hz with rfl|rfl
      · exact hx
      · exact hs.mp hx
    · apply ho
      refine mem_filter.mpr ⟨he, ?_⟩
      intro z hz
      rcases Sym2.mem_iff.mp hz with rfl|rfl
      · exact hx
      · exact mt hs.mpr hx

theorem tsum_split {α β γ : Type} (j : α × β ↪ γ) (w : γ → ℝ)
    (u : α → ℝ) (v : β → ℝ) (P : Set γ) (Q : Set α) (R : Set β)
    (hu : Summable u) (hv : Summable v) (hu0 : 0 ≤ u) (hv0 : 0 ≤ v)
    (hr : P ⊆ Set.range j)
    (hp : ∀ p, j p ∈ P ↔ p.1 ∈ Q ∧ p.2 ∈ R)
    (hw : ∀ p, w (j p) = u p.1 * v p.2) :
    ∑' x, P.indicator w x = (∑' x, Q.indicator u x) * ∑' y, R.indicator v y := by
  have hf : Function.support (P.indicator w) ⊆ Set.range j := by
    intro x hx
    apply hr
    by_contra hn
    exact hx (Set.indicator_of_notMem hn _)
  have hQ := hu.indicator Q
  have hR := hv.indicator R
  rw [← j.injective.tsum_eq hf, hQ.tsum_mul_tsum hR (hQ.mul_of_nonneg hR
    (Set.indicator_nonneg (fun x _ => hu0 x)) (Set.indicator_nonneg (fun y _ => hv0 y)))]
  refine tsum_congr fun p => ?_
  simp only [Set.indicator_apply, hp p, hw p]
  split_ifs <;> simp_all

variable (E F : Finset (Sym2 V)) (J : Sym2 V → ℝ) (S : Finset V)

/-- Factor a marked current with no crossing of the cut. The marks and the
additional event are internal, so that the outside is an independent vacuum. -/
theorem event_cut (M : Set V) (hM : M ⊆ S) (hJ : ∀ e ∈ E, 0 ≤ J e)
    (P : SimpleGraph V → Prop) :
    event E J M (fun G => closed S G ∧ P (internal S G)) =
      event (inner E S) J M P * currentSum (outer E S) J ∅ := by
  have hi : ∀ e ∈ inner E S, 0 ≤ J e := fun e h => hJ e (inner_sub E S h)
  have ho : ∀ e ∈ outer E S, 0 ≤ J e := fun e h => hJ e (outer_sub E S h)
  unfold event currentSum
  refine tsum_split (cutJoin E S) _ _ _ _ _ _
    (summable_currentWeight _ _ hi) (summable_currentWeight _ _ ho)
    (currentWeight_nonneg _ _ hi) (currentWeight_nonneg _ _ ho) ?_ ?_ (cutJoin_weight E S J)
  · exact fun n hn => cutJoin_range E S n hn.2.1
  · intro p
    have hs := cutJoin_sources E S p M ∅ hM (by simp)
    rw [Set.union_empty] at hs
    simp only [Set.mem_ofPred_eq, hs, cutJoin_closed, cutJoin_internal, true_and]
    tauto

/-- Simultaneously join two pairs of currents, regrouping by side. -/
def pairedJoin :
    (((inner E S → ℕ) × (inner F S → ℕ)) × ((outer E S → ℕ) × (outer F S → ℕ))) ↪
      ((E → ℕ) × (F → ℕ)) where
  toFun p := (cutJoin E S (p.1.1, p.2.1), cutJoin F S (p.1.2, p.2.2))
  inj' p q h := by
    have h1 := (cutJoin E S).injective (congrArg Prod.fst h)
    have h2 := (cutJoin F S).injective (congrArg Prod.snd h)
    exact Prod.ext (Prod.ext (Prod.mk.inj h1).1 (Prod.mk.inj h2).1)
      (Prod.ext (Prod.mk.inj h1).2 (Prod.mk.inj h2).2)

private theorem pair_weight_split (M : Set V)
    (hE : ∀ e ∈ E, 0 ≤ J e) (hF : ∀ e ∈ F, 0 ≤ J e) :
    ∑' p : (E → ℕ) × (F → ℕ),
      Set.indicator {p : (E → ℕ) × (F → ℕ) | currentSources E p.1 = M ∧
        currentSources F p.2 = ∅}
        (fun p => currentWeight E J p.1 * currentWeight F J p.2) p =
      currentSum E J M * currentSum F J ∅ := by
  unfold currentSum
  exact tsum_split (Function.Embedding.refl _) _ _ _ _ _ _
    (summable_currentWeight _ _ hE) (summable_currentWeight _ _ hF)
    (currentWeight_nonneg _ _ hE) (currentWeight_nonneg _ _ hF)
    (fun p _ => ⟨p, rfl⟩) (fun _ => Iff.rfl) (fun _ => rfl)

/-- Cut the union of two currents. The first carries arbitrary exterior
marks and the second is a vacuum. The edge sets may differ. -/
theorem mixedMarked_cut (M : Set V) (hM : ∀ x ∈ M, x ∉ S)
    (hE : ∀ e ∈ E, 0 ≤ J e) (hF : ∀ e ∈ F, 0 ≤ J e) (P : SimpleGraph V → Prop) :
    mixedMarked E F J M (fun G => closed S G ∧ P (internal S G)) =
      mixed (inner E S) (inner F S) J P * currentSum (outer E S) J M *
        currentSum (outer F S) J ∅ := by
  have hi : ∀ e ∈ inner E S, 0 ≤ J e := fun e h => hE e (inner_sub E S h)
  have hi' : ∀ e ∈ inner F S, 0 ≤ J e := fun e h => hF e (inner_sub F S h)
  have ho : ∀ e ∈ outer E S, 0 ≤ J e := fun e h => hE e (outer_sub E S h)
  have ho' : ∀ e ∈ outer F S, 0 ≤ J e := fun e h => hF e (outer_sub F S h)
  rw [mul_assoc, ← pair_weight_split _ _ J M ho ho']
  unfold mixedMarked mixed
  refine tsum_split (pairedJoin E F S) _ _ _ _ _ _
    ((summable_currentWeight _ _ hi).mul_of_nonneg (summable_currentWeight _ _ hi')
      (currentWeight_nonneg _ _ hi) (currentWeight_nonneg _ _ hi'))
    ((summable_currentWeight _ _ ho).mul_of_nonneg (summable_currentWeight _ _ ho')
      (currentWeight_nonneg _ _ ho) (currentWeight_nonneg _ _ ho'))
    (fun p => mul_nonneg (currentWeight_nonneg _ _ hi p.1) (currentWeight_nonneg _ _ hi' p.2))
    (fun p => mul_nonneg (currentWeight_nonneg _ _ ho p.1) (currentWeight_nonneg _ _ ho' p.2))
    ?_ ?_ ?_
  · rintro ⟨n,m⟩ hp
    have hc := (closed_sup S _ _).mp hp.2.2.1
    obtain ⟨⟨u,v⟩, hu⟩ := cutJoin_range E S n hc.1
    obtain ⟨⟨w,z⟩, hw⟩ := cutJoin_range F S m hc.2
    exact ⟨((u,w), (v,z)), Prod.ext hu hw⟩
  · rintro ⟨⟨u,w⟩,v,z⟩
    have hs := cutJoin_sources E S (u,v) ∅ M (Set.empty_subset _) hM
    have ht := cutJoin_sources F S (w,z) ∅ ∅ (Set.empty_subset _) (by simp)
    rw [Set.empty_union] at hs ht
    have hj : pairedJoin E F S ((u,w),v,z) = (cutJoin E S (u,v), cutJoin F S (w,z)) := rfl
    simp only [Set.mem_ofPred_eq, hj,
      hs, ht, closed_sup, cutJoin_closed, internal_sup, cutJoin_internal]
    tauto
  · rintro ⟨⟨u,w⟩,v,z⟩
    change currentWeight E J (cutJoin E S (u,v)) * currentWeight F J (cutJoin F S (w,z)) = _
    rw [cutJoin_weight, cutJoin_weight]
    exact mul_mul_mul_comm _ _ _ _

/-- The vacuum specialization of the two-current cut, used for the ghost
component law and the missed-connection event. -/
theorem mixed_cut (hE : ∀ e ∈ E, 0 ≤ J e) (hF : ∀ e ∈ F, 0 ≤ J e)
    (P : SimpleGraph V → Prop) :
    mixed E F J (fun G => closed S G ∧ P (internal S G)) =
      mixed (inner E S) (inner F S) J P * currentSum (outer E S) J ∅ *
        currentSum (outer F S) J ∅ :=
  mixedMarked_cut E F J S ∅ (by simp) hE hF P

end
end Magnetization.RC
