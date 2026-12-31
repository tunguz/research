import Magnetization.CertificateVolume
import Magnetization.CertificateCubic

/-! # Identifying plus-boundary subvolumes with induced graphs -/

noncomputable section

namespace Magnetization.Certificate

open Magnetization.Certificate.Inner Outer Finset

variable {α : Type*} [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj] (A : Finset α)

omit [DecidableEq α] in
lemma induced_neighbors (T : Finset A) (x : A) :
    (nbr (G.induce (A : Set α)) T x).card =
      (nbr G (T.map (Function.Embedding.subtype _)) x.val).card := by
  unfold nbr
  rw [filter_map, card_map]
  rfl

omit [DecidableEq α] in
lemma induced_edges (T : Finset A) :
    edgeCount (G.induce (A : Set α)) T =
      edgeCount G (T.map (Function.Embedding.subtype _)) := by
  apply Nat.eq_of_mul_eq_mul_left (show 0 < 2 by decide)
  rw [edgeCount_twice, edgeCount_twice, sum_map]
  exact sum_congr rfl fun x _ ↦ induced_neighbors G A T x

omit [DecidableEq α] in
lemma induced_degree (hdeg : ∀ x ∈ A, (nbr G A x).card ≤ 6) (x : A) :
    (nbr (G.induce (A : Set α)) univ x).card ≤ 6 := by
  change (nbr (G.induce (A : Set α)) (univ : Finset A) x).card ≤ 6
  rw [induced_neighbors, ← attach_eq_univ, attach_map_val]
  exact hdeg x x.property

/-- Both polynomials count the same occupied sets with the same boundary exponent. -/
lemma induced_Qeval (z Y : ℂ) :
    Qeval (G.induce (A : Set α)) z Y = volumeQ G z Y A := by
  let e : A ↪ α := Function.Embedding.subtype _
  rw [← volumeQ_eq_Qeval, volumeQ, volumeQ]
  refine sum_bij (fun T _ ↦ T.map e) ?_ ?_ ?_ ?_
  · intro T _
    apply mem_powerset.mpr
    intro i hi
    obtain ⟨j, _, rfl⟩ := mem_map.mp hi
    exact j.property
  · intro T _ U _ h
    exact Finset.map_injective e h
  · intro S hS
    refine ⟨(univ : Finset A).filter fun x ↦ x.val ∈ S, mem_powerset.mpr (subset_univ _), ?_⟩
    ext i
    rw [mem_map]
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact (mem_filter.mp hj).2
    · intro hi
      exact ⟨⟨i, mem_powerset.mp hS hi⟩, mem_filter.mpr ⟨mem_univ _, hi⟩, rfl⟩
  · intro T _
    rw [card_map, induced_edges]

end Magnetization.Certificate
