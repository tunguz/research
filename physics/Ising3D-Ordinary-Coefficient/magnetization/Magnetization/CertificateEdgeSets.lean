import Magnetization.CertificateNeighborhood

/-!
# Undirected edges of a cluster

Embedded edge sets put internal edges and boundary edges in the same
finite sample space for the percolation comparison.
-/

namespace Magnetization.Certificate.Inner

open Finset Magnetization.Certificate.Outer

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Edges induced on S, viewed as unordered pairs in the ambient vertex type. -/
def internal (S : Finset V) : Finset (Sym2 V) :=
  (G.induce (S : Set V)).edgeFinset.map
    (Function.Embedding.subtype (· ∈ (S : Set V))).sym2Map

omit [DecidableEq V] in
theorem mem_internal {u v : V} {S : Finset V} :
    s(u,v) ∈ internal G S ↔ G.Adj u v ∧ u ∈ S ∧ v ∈ S := by
  rw [internal, mem_map]
  constructor
  · rintro ⟨e, he, h⟩
    induction e using Sym2.inductionOn with
    | _ i j =>
      change s(i.val,j.val) = s(u,v) at h
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
      change G.Adj i.val j.val at he
      rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨he, i.property, j.property⟩
      · exact ⟨he.symm, j.property, i.property⟩
  · rintro ⟨h, hu, hv⟩
    refine ⟨s(⟨u, hu⟩,⟨v, hv⟩), ?_, rfl⟩
    rwa [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]

omit [DecidableEq V] in
theorem card_internal (S : Finset V) : (internal G S).card = edgeCount G S := by
  rw [internal, card_map, edgeCount]

/-- Edges having one endpoint in S and the other in T. -/
def cross (S T : Finset V) : Finset (Sym2 V) :=
  S.biUnion fun i ↦ (nbr G T i).image fun j ↦ s(i,j)

theorem mem_cross {u v : V} {S T : Finset V} :
    s(u,v) ∈ cross G S T ↔ G.Adj u v ∧ ((u ∈ S ∧ v ∈ T) ∨ (u ∈ T ∧ v ∈ S)) := by
  rw [cross, mem_biUnion]
  constructor
  · rintro ⟨i, hi, h⟩
    obtain ⟨j, hj, he⟩ := mem_image.mp h
    obtain ⟨hjt, hij⟩ := mem_filter.mp hj
    rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hij, .inl ⟨hi, hjt⟩⟩
    · exact ⟨hij.symm, .inr ⟨hjt, hi⟩⟩
  · rintro ⟨h, ⟨hu,hv⟩ | ⟨hu,hv⟩⟩
    · exact ⟨u, hu, mem_image.mpr ⟨v, mem_filter.mpr ⟨hv, h⟩, rfl⟩⟩
    · exact ⟨v, hv, mem_image.mpr ⟨u, mem_filter.mpr ⟨hu, h.symm⟩, Sym2.eq_swap⟩⟩

theorem edges_union {S T : Finset V} (_hd : Disjoint S T) :
    internal G (S ∪ T) = (internal G S ∪ cross G S T) ∪ internal G T := by
  ext e
  induction e using Sym2.inductionOn with
  | _ i j =>
    simp only [mem_union, mem_internal, mem_cross]
    tauto

theorem edges_disjoint {S T : Finset V} (hd : Disjoint S T) :
    Disjoint (internal G S) (cross G S T) ∧
      Disjoint (internal G S ∪ cross G S T) (internal G T) := by
  have h := disjoint_left.mp hd
  constructor <;> rw [disjoint_left] <;> intro e <;> induction e using Sym2.inductionOn <;>
    simp only [mem_union, mem_internal, mem_cross] <;> grind

/-- The cross edges and both ends of every internal edge use distinct
degree slots. -/
theorem cross_size {A S : Finset V} (hdeg : ∀ i ∈ A, (nbr G A i).card ≤ 6) (hs : S ⊆ A) :
    (cross G S (A \ S)).card ≤ 2 * (3 * S.card - edgeCount G S) := by
  have h : (cross G S (A \ S)).card + 2 * edgeCount G S ≤ 6 * S.card := by
    rw [edgeCount_twice, cross]
    calc
      _ ≤ (∑ i ∈ S, (nbr G (A \ S) i).card) + ∑ i ∈ S, (nbr G S i).card :=
        Nat.add_le_add_right (card_biUnion_le.trans (sum_le_sum fun _ _ ↦ card_image_le)) _
      _ = ∑ i ∈ S, (nbr G A i).card := by
        rw [← sum_add_distrib]
        refine sum_congr rfl fun i _ ↦ ?_
        have hdiff : nbr G (A \ S) i = nbr G A i \ nbr G S i := by
          ext
          simp only [nbr, mem_filter, mem_sdiff]
          tauto
        rw [hdiff]
        exact card_sdiff_add_card_eq_card (filter_subset_filter _ hs)
      _ ≤ ∑ _i ∈ S, 6 := sum_le_sum fun i hi ↦ hdeg i (hs hi)
      _ = 6 * S.card := by simp [Nat.mul_comm]
  omega

end Magnetization.Certificate.Inner
