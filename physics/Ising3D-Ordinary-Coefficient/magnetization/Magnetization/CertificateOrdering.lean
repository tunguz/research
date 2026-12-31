import Magnetization.CertificateRooted
import Magnetization.CertificateExtrema

/-!
# Ordering a rooted cubic cluster

An extremal vertex has at most three neighbours. If removing it separates
the graph, keep the component containing the prescribed root fixed and
apply the same argument on its complement, rooted at the separating vertex.
-/

namespace Magnetization.Certificate.Inner

open Finset Magnetization.Certificate.Outer

variable {V : Type*} {G : SimpleGraph V} {x : V} {S : Finset V}

/-- A closed set containing the root contains the whole rooted component. -/
private lemma rooted_subset [DecidableEq V] {A U : Finset V} (h : Rooted G x S)
    (hs : S ⊆ A) (hx : x ∈ U) (hc : ∀ i ∈ U, ∀ j ∈ A, G.Adj i j → j ∈ U) :
    S ⊆ U := by
  have he := h.2 (S ∩ U) inter_subset_left (mem_inter.mpr ⟨h.1, hx⟩)
    (fun i hi j hj hij ↦ mem_inter.mpr ⟨hj, hc i (mem_inter.mp hi).2 j (hs hj) hij⟩)
  have hsu : S ∩ U ⊆ U := inter_subset_right
  rwa [he] at hsu

variable [DecidableEq V] [DecidableRel G.Adj]

/-- A non-root in a rooted set cannot be isolated. -/
private lemma rooted_degree_pos {y : V} (h : Rooted G x S)
    (hy : y ∈ S) (hyx : y ≠ x) : 1 ≤ (nbr G (S.erase y) y).card := by
  apply card_pos.mpr
  by_contra hn
  have he := h.2 (S.erase y) (erase_subset _ _) (mem_erase.mpr ⟨hyx.symm, h.1⟩)
    (fun i hi j hj hij ↦ mem_erase.mpr ⟨fun hjy ↦ hn ⟨i, mem_filter.mpr
      ⟨hi, hjy ▸ hij.symm⟩⟩, hj⟩)
  exact notMem_erase y S (he.symm ▸ hy)

/-- If every nontrivial subset has a vertex other than a chosen root of degree
at most three, the vertex can also preserve connectivity on removal. -/
theorem removable_of_small_degree
    (hsmall : ∀ {x : V} {A : Finset V}, x ∈ A → 1 < A.card →
      ∃ y ∈ A, y ≠ x ∧ (nbr G (A.erase y) y).card ≤ 3)
    (hr : Rooted G x S) (hc : 1 < S.card) :
    ∃ y ∈ S, y ≠ x ∧ Rooted G x (S.erase y) ∧
      (nbr G (S.erase y) y).card ∈ Set.Icc 1 3 := by
  induction S using Finset.strongInductionOn generalizing x with
  | _ S ih =>
    obtain ⟨y, hy, hyx, hd⟩ := hsmall hr.1 hc
    obtain ⟨T, ⟨ht, hte, hcl⟩, _⟩ :=
      unique_rooted G (S.erase y) (mem_erase.mpr ⟨hyx.symm, hr.1⟩)
    by_cases he : T = S.erase y
    · exact ⟨y, hy, hyx, he ▸ ht, rooted_degree_pos hr hy hyx, hd⟩
    have hts : T ⊆ S := hte.trans (erase_subset _ _)
    have hyt : y ∉ T := fun h ↦ notMem_erase _ _ (hte h)
    -- Every edge leaving T inside S ends at y.
    have hcross (i : V) (hi : i ∈ T) (j : V) (hj : j ∈ S) (hij : G.Adj i j) :
        j ∈ T ∨ j = y := by
      by_cases hjy : j = y
      · exact Or.inr hjy
      · exact Or.inl (hcl i hi j (mem_erase.mpr ⟨hjy, hj⟩) hij)
    let B := S \ T
    have hyb : y ∈ B := mem_sdiff.mpr ⟨hy, hyt⟩
    have hb : Rooted G y B := by
      refine ⟨hyb, ?_⟩
      intro U hu hyu hclosed
      have heq : T ∪ U = S := by
        apply hr.2 _ (union_subset hts (hu.trans sdiff_subset)) (mem_union_left _ ht.1)
        intro i hi j hj hij
        apply mem_union.mpr
        rcases mem_union.mp hi with hit | hiu
        · rcases hcross i hit j hj hij with h | rfl
          · exact Or.inl h
          · exact Or.inr hyu
        · by_cases hjt : j ∈ T
          · exact Or.inl hjt
          · exact Or.inr (hclosed i hiu j (mem_sdiff.mpr ⟨hj, hjt⟩) hij)
      apply Subset.antisymm hu
      intro i hi
      obtain ⟨his, hit⟩ := mem_sdiff.mp hi
      exact (mem_union.mp (heq.symm ▸ his : i ∈ T ∪ U)).resolve_left hit
    have hbs : B ⊂ S := Finset.ssubset_iff_subset_ne.mpr ⟨sdiff_subset, fun e ↦
      (mem_sdiff.mp (show x ∈ B by rw [e]; exact hr.1)).2 ht.1⟩
    have hbc : 1 < B.card := by
      obtain ⟨z, hze, hzt⟩ := exists_mem_notMem_of_card_lt_card
        (card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hte, he⟩))
      exact one_lt_card.mpr ⟨z, mem_sdiff.mpr ⟨(mem_erase.mp hze).2, hzt⟩,
        y, hyb, (mem_erase.mp hze).1⟩
    obtain ⟨z, hzb, hzy, hrz, hdz⟩ := ih B hbs hb hbc
    obtain ⟨hzs, hzt⟩ := mem_sdiff.mp hzb
    have hzx : z ≠ x := fun h ↦ hzt (h.symm ▸ ht.1)
    refine ⟨z, hzs, hzx, ?_, ?_⟩
    · refine ⟨mem_erase.mpr ⟨hzx.symm, hr.1⟩, ?_⟩
      intro U hu hxu hclosed
      have htu : T ⊆ U := rooted_subset ht (subset_erase.mpr ⟨hts, hzt⟩) hxu hclosed
      have hyu : y ∈ U := by
        by_contra hyu
        have hts' := hr.2 T hts ht.1 (fun i hi j hj hij ↦
          (hcross i hi j hj hij).resolve_right (fun e ↦ hyu
            (e ▸ hclosed i (htu hi) j (mem_erase.mpr ⟨e ▸ hzy.symm, hj⟩) hij)))
        exact hyt (hts'.symm ▸ hy)
      have hbu : B.erase z ⊆ U := rooted_subset hrz
        (erase_subset_erase _ (show B ⊆ S from sdiff_subset)) hyu hclosed
      apply Subset.antisymm hu
      intro j hj
      by_cases hjt : j ∈ T
      · exact htu hjt
      · exact hbu (mem_erase.mpr ⟨(mem_erase.mp hj).1,
          mem_sdiff.mpr ⟨(mem_erase.mp hj).2, hjt⟩⟩)
    · refine ⟨rooted_degree_pos hr hzs hzx, le_trans (card_le_card ?_) hdz.2⟩
      intro j hj
      obtain ⟨hj', haj⟩ := mem_filter.mp hj
      obtain ⟨hjz, hjs⟩ := mem_erase.mp hj'
      exact mem_filter.mpr ⟨mem_erase.mpr ⟨hjz, mem_sdiff.mpr ⟨hjs, fun hjt ↦
        hzt ((hcross j hjt z hzs haj.symm).resolve_right hzy)⟩⟩, haj⟩

open Ising3D

/-- Iterating this deletion down to the singleton gives the desired
ordering, with the root first and at most three earlier neighbours. -/
theorem removable_cubic {x : Site} {S : Finset Site} (hr : Rooted cubic x S)
    (hc : 1 < S.card) :
    ∃ y ∈ S, y ≠ x ∧ Rooted cubic x (S.erase y) ∧
      (nbr cubic (S.erase y) y).card ∈ Set.Icc 1 3 :=
  removable_of_small_degree small_degree_cubic hr hc

end Magnetization.Certificate.Inner
