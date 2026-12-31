import Magnetization.RCSwitch

/-!
# Path exchange on individual labelled copies

At fixed total multiplicity `m`, an allocation records the labels of
the second colour on each bond. For a walk in the union we exchange
the colour of label zero on every traversal, equivalently toggling label
zero on bonds traversed an odd number of times. The same walk reverses
the exchange. Its choice is independent of the allocation.
-/

namespace Magnetization.RC

open Ising3D Finset

variable {V : Type} [DecidableEq V] {E : Finset (Sym2 V)} {m : E → ℕ} {c d : V}

omit [DecidableEq V] in
private theorem odd_toggle {α : Type} [DecidableEq α] (s : Finset α) (a : α) :
    Odd (symmDiff s {a}).card ↔ ¬Odd s.card := by
  by_cases ha : a ∈ s
  · have he : symmDiff s {a} = s.erase a := by
      ext x
      simp only [mem_symmDiff, mem_singleton, mem_erase]
      grind
    rw [he, card_erase_of_mem ha, Nat.odd_sub (card_pos.mpr ⟨a, ha⟩)]
    simp
  · have he : symmDiff s {a} = insert a s := by
      ext x
      simp only [mem_symmDiff, mem_singleton, mem_insert]
      grind
    rw [he, card_insert_of_notMem ha, Nat.odd_add_one]

/-- Every traversed bond has at least one labelled copy. -/
theorem walk_label_pos (p : (currentGraph E m).Walk c d) (e : E)
    (h : Odd (p.edges.count (e : Sym2 V))) : 0 < m e := by
  have he := p.edges_subset_edgeSet (List.count_pos_iff.mp h.pos)
  rw [currentGraph, SimpleGraph.edgeSet_fromEdgeSet] at he
  obtain ⟨⟨_, hp⟩, _⟩ := he
  exact hp

/-- On each bond, toggle the first copy if the walk uses the bond oddly. -/
def exchange (p : (currentGraph E m).Walk c d) (L : (e : E) → Finset (Fin (m e))) :
    (e : E) → Finset (Fin (m e)) :=
  fun e ↦ if h : Odd (p.edges.count (e : Sym2 V)) then
    symmDiff (L e) {⟨0, walk_label_pos p e h⟩} else L e

theorem exchange_involutive (p : (currentGraph E m).Walk c d) :
    Function.Involutive (exchange p) := by
  intro L
  funext e
  by_cases he : Odd (p.edges.count (e : Sym2 V)) <;>
    simp only [exchange, he, ↓reduceDIte, symmDiff_symmDiff_cancel_right]

/-- Along the walk, internal vertices lose and gain equal parity. The
two endpoints toggle, cancelling each other for a closed walk. -/
theorem exchange_sources (p : (currentGraph E m).Walk c d)
    (L : (e : E) → Finset (Fin (m e))) :
    currentSources E (fun e ↦ (exchange p L e).card) =
      symmDiff (currentSources E (fun e ↦ (L e).card)) (marks c d) := by
  have hw : currentSources E (fun e ↦ p.edges.count (e : Sym2 V)) = marks c d :=
    currentSources_walk E m p
  rw [← hw, currentSources_eq_indCurrent E (fun e ↦ (exchange p L e).card),
    currentSources_eq_indCurrent E (fun e ↦ (L e).card),
    currentSources_eq_indCurrent E (fun e ↦ p.edges.count (e : Sym2 V)),
    ← currentSources_indCurrent_symmDiff]
  congr 2
  ext e
  rw [mem_filter, mem_symmDiff, mem_filter, mem_filter]
  by_cases he : Odd (p.edges.count (e : Sym2 V)) <;> simp [exchange, he, odd_toggle]

/-- The complementary colour also exchanges the endpoint pair. -/
theorem exchange_other_sources (p : (currentGraph E m).Walk c d)
    (L : (e : E) → Finset (Fin (m e))) :
    currentSources E (m - fun e ↦ (exchange p L e).card) =
      symmDiff (currentSources E (m - fun e ↦ (L e).card)) (marks c d) := by
  have hcomp (T : (e : E) → Finset (Fin (m e))) :
      currentSources E (m - fun e ↦ (T e).card) =
        symmDiff (currentSources E m) (currentSources E (fun e ↦ (T e).card)) := by
    have hle : (fun e ↦ (T e).card) ≤ m := fun e ↦ by
      simpa only [Fintype.card_fin] using card_le_univ (T e)
    have ht := currentSources_add E (m - fun e ↦ (T e).card) (fun e ↦ (T e).card)
    rw [tsub_add_cancel_of_le hle] at ht
    rw [ht, symmDiff_symmDiff_cancel_right]
  rw [hcomp (exchange p L), hcomp L, exchange_sources, symmDiff_assoc]

/-- The concrete bijection between allocations with prescribed sources.
The first colour is the complement of the displayed label set on each
bond and changes its sources by the same pair. -/
def exchangeEquiv (p : (currentGraph E m).Walk c d) (M : Set V) :
    {L : (e : E) → Finset (Fin (m e)) // currentSources E (fun e ↦ (L e).card) = M} ≃
    {L : (e : E) → Finset (Fin (m e)) //
      currentSources E (fun e ↦ (L e).card) = symmDiff M (marks c d)} where
  toFun L := ⟨exchange p L.val, by rw [exchange_sources, L.property]⟩
  invFun L := ⟨exchange p L.val, by
    rw [exchange_sources, L.property, symmDiff_symmDiff_cancel_right]⟩
  left_inv L := Subtype.ext (exchange_involutive p L.val)
  right_inv L := Subtype.ext (exchange_involutive p L.val)

/-- The exchange preserves the number of allocations for any initial
source set, with the endpoint pair toggled. -/
theorem allocations_exchange (p : (currentGraph E m).Walk c d) (M : Set V) :
    allocations E m M = allocations E m (symmDiff M (marks c d)) := by
  classical
  simpa only [Fintype.card_subtype, allocations] using Fintype.card_congr (exchangeEquiv p M)

end Magnetization.RC
