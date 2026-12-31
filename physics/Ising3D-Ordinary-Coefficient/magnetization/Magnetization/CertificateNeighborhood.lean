import Magnetization.CertificateGas

/-!
# Sizes of the half-boundary and the volume after deletion

In a graph of maximum degree six, each internal edge uses two degree slots.
The remaining slots cover every vertex outside the cluster that is adjacent
to it. This gives the number of single-site deletions used in Section 5.
-/

namespace Magnetization.Certificate.Inner

open Magnetization.Certificate.Outer Finset

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The available volume after excluding a cluster and its neighbours. -/
def rest (A S : Finset V) : Finset V :=
  A.filter (fun j ↦ j ∉ S ∧ ∀ i ∈ S, ¬ G.Adj i j)

/-- Bound the distinct external neighbours by the available degree slots. -/
private theorem boundary_slots {A S : Finset V}
    (hdeg : ∀ i ∈ A, (nbr G A i).card ≤ 6) (hs : S ⊆ A) :
    (S.biUnion (fun i ↦ nbr G A i \ nbr G S i)).card + 2 * edgeCount G S ≤ 6 * S.card := by
  rw [edgeCount_twice]
  calc
    _ ≤ (∑ i ∈ S, (nbr G A i \ nbr G S i).card) + ∑ i ∈ S, (nbr G S i).card :=
      Nat.add_le_add_right card_biUnion_le _
    _ = ∑ i ∈ S, (nbr G A i).card := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun i _ ↦ card_sdiff_add_card_eq_card (filter_subset_filter _ hs)
    _ ≤ ∑ _i ∈ S, 6 := sum_le_sum fun i hi ↦ hdeg i (hs hi)
    _ = 6 * S.card := by simp [Nat.mul_comm]

theorem half_boundary {A S : Finset V} (hdeg : ∀ i ∈ A, (nbr G A i).card ≤ 6)
    (hs : S ⊆ A) : edgeCount G S ≤ 3 * S.card := by
  have := boundary_slots G hdeg hs
  omega

/-- From the volume with one root removed, at most the remaining cluster
size plus its full edge boundary many more deletions are needed. -/
theorem rest_size {A S : Finset V} (hdeg : ∀ i ∈ A, (nbr G A i).card ≤ 6)
    (hs : S ⊆ A) {x : V} (hx : x ∈ S) :
    rest G A S ⊆ A.erase x ∧
    (A.erase x).card ≤ (rest G A S).card + (S.card - 1) + 2 * (3 * S.card - edgeCount G S) := by
  constructor
  · intro y hy
    obtain ⟨hyA, hyS, _⟩ := mem_filter.mp hy
    exact mem_erase.mpr ⟨fun he ↦ hyS (he.symm ▸ hx), hyA⟩
  · let B := S.biUnion (fun i ↦ nbr G A i \ nbr G S i)
    have hcover : A ⊆ (rest G A S ∪ S) ∪ B := by
      intro y hy
      by_cases hyS : y ∈ S
      · exact mem_union.mpr (.inl (mem_union.mpr (.inr hyS)))
      by_cases h : ∀ i ∈ S, ¬ G.Adj i y
      · exact mem_union.mpr (.inl (mem_union.mpr (.inl (mem_filter.mpr ⟨hy, hyS, h⟩))))
      push Not at h
      obtain ⟨i, hi, ha⟩ := h
      exact mem_union.mpr (.inr (mem_biUnion.mpr ⟨i, hi,
        mem_sdiff.mpr ⟨mem_filter.mpr ⟨hy, ha⟩, fun he ↦ hyS (mem_filter.mp he).1⟩⟩))
    have hcard := (card_le_card hcover).trans (card_union_le _ _)
    have hrest := card_union_le (rest G A S) S
    have hslots : B.card + 2 * edgeCount G S ≤ 6 * S.card := boundary_slots G hdeg hs
    have hxA := card_erase_add_one (hs hx)
    omega

/-- No occupied edge crosses between a cluster and any set in its remaining volume. -/
theorem edgeCount_rest_union {A S T : Finset V} (hT : T ⊆ rest G A S) :
    edgeCount G (S ∪ T) = edgeCount G S + edgeCount G T := by
  have ht (j : V) (hj : j ∈ T) : j ∉ S ∧ ∀ i ∈ S, ¬ G.Adj i j :=
    (mem_filter.mp (hT hj)).2
  have hst : Disjoint S T := disjoint_left.mpr fun _ hi hj ↦ (ht _ hj).1 hi
  apply Nat.eq_of_mul_eq_mul_left (show 0 < 2 by decide)
  rw [Nat.mul_add, edgeCount_twice, edgeCount_twice, edgeCount_twice, sum_union hst]
  congr 1
  · refine sum_congr rfl fun i hi ↦ congrArg Finset.card ?_
    ext j
    simp only [nbr, mem_filter, mem_union]
    exact ⟨fun h ↦ ⟨h.1.resolve_right (fun hj ↦ (ht j hj).2 i hi h.2), h.2⟩,
      fun h ↦ ⟨Or.inl h.1, h.2⟩⟩
  · refine sum_congr rfl fun i hi ↦ congrArg Finset.card ?_
    ext j
    simp only [nbr, mem_filter, mem_union]
    exact ⟨fun h ↦ ⟨h.1.resolve_left (fun hj ↦ (ht i hi).2 j hj h.2.symm), h.2⟩,
      fun h ↦ ⟨Or.inr h.1, h.2⟩⟩

end Magnetization.Certificate.Inner
