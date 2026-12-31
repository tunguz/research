import Magnetization.CertificateMass
import Magnetization.CertificateEvents
import Magnetization.CertificateEdgeSets

/-!
# Witness events for percolation on the inner disk

The edges of a cluster, the edges leaving it and the edges in the remainder
are disjoint blocks. Requiring every crossing edge to be closed and the
internal edges to connect the cluster forces its identity.
-/

noncomputable section

namespace Magnetization.Certificate.Inner

open Finset Magnetization.Certificate.Outer

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Passing to a larger component requires at least one open joining edge. -/
theorem joined_insert {S : Finset V} {x y : V} (hy : y ∉ S) :
    mass (internal G S) (Joined x S) * (1 - q ^ (nbr G S y).card) ≤
      mass (internal G (insert y S)) (Joined x (insert y S)) := by
  have hd : Disjoint S {y} := disjoint_singleton_right.mpr hy
  have he : internal G {y} = ∅ := by
    ext e
    induction e using Sym2.inductionOn with
    | _ i j =>
      simp only [mem_internal, mem_singleton, notMem_empty, iff_false]
      rintro ⟨h, rfl, rfl⟩
      exact G.loopless.irrefl _ h
  have hud := edges_union G hd
  rw [he, union_empty, union_comm S, singleton_union] at hud
  have hc : (cross G S {y}).card = (nbr G S y).card := by
    have h := congrArg card hud
    rw [card_internal, card_union_of_disjoint (edges_disjoint G hd).1, card_internal,
      edgeCount_insert G S y hy] at h
    omega
  rw [hud, ← hc, ← mass_nonempty]
  refine mass_union_le (edges_disjoint G hd).1 _ _ _ ?_
  rintro T _ ht U hu ⟨e, he⟩
  obtain ⟨i, hi, hmem⟩ := mem_biUnion.mp (show e ∈ cross G S {y} from hu he)
  obtain ⟨j, hj, rfl⟩ := mem_image.mp hmem
  have hjy := mem_singleton.mp (mem_filter.mp hj).1
  subst j
  exact (ht.mono (show T ⊆ T ∪ U from subset_union_left)).insert hi (mem_union_right _ he)

/-- Closing all edges to the complement costs at most one q factor for
each available degree slot. Missing neighbours have no edge to close. -/
theorem event_lower {A S : Finset V} (x : V) (hs : S ⊆ A)
    (hdeg : ∀ i ∈ A, (nbr G A i).card ≤ 6) :
    q ^ (2 * (3 * S.card - edgeCount G S)) * mass (internal G S) (Joined x S) ≤
      mass (internal G A) (Event A x S) := by
  let T := A \ S
  have hd : Disjoint S T := disjoint_left.mpr (fun _ h₁ h₂ ↦ (mem_sdiff.mp h₂).2 h₁)
  let Z := internal G S ∪ cross G S T
  have hc : q ^ (2 * (3 * S.card - edgeCount G S)) ≤ q ^ (cross G S T).card :=
    pow_le_pow_of_le_one (by norm_num [q]) (by norm_num [q]) (cross_size G hdeg hs)
  have hu : internal G A = Z ∪ internal G T := by
    have h := edges_union G hd
    rw [show S ∪ T = A from union_sdiff_of_subset hs] at h
    exact h
  let closed (U : Finset (Sym2 V)) := U ⊆ internal G S ∧ Joined x S U
  have h1 : mass (internal G S) (Joined x S) * q ^ (cross G S T).card ≤ mass Z closed := by
    rw [← mass_empty]
    apply mass_union_le (edges_disjoint G hd).1
    rintro U hu hj _ _ rfl
    rw [union_empty]
    exact ⟨hu, hj⟩
  have h2 : mass Z closed * mass (internal G T) (fun _ ↦ True) ≤
      mass (internal G A) (Event A x S) := by
    rw [hu]
    refine mass_union_le (edges_disjoint G hd).2 _ _ _ ?_
    rintro U _ ⟨hus, hj⟩ W hw -
    refine ⟨hj.mono subset_union_left, hs, fun i hi j _ hij ↦ ?_⟩
    rcases mem_union.mp hij with h | h
    · exact ((mem_internal G).mp (hus h)).2.2
    · exact (disjoint_left.mp hd hi ((mem_internal G).mp (hw h)).2.1).elim
  rw [mass_all, mul_one] at h2
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left hc (mass_nonneg _ _)).trans (h1.trans h2)

end Magnetization.Certificate.Inner
