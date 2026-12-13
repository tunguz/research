import DoroPilot.ComponentQ0

/-!
# Commutation of distinct components

The finite-group component lemma follows by descent to proper normal overgroups and the
three subgroups lemma. The argument follows the proof of Theorem 2.3.10 in G. L. Morgan,
*Symmetric graphs of valency 5*. No classification hypothesis enters here.
-/

namespace Doro

open Subgroup

variable {G : Type*} [Group G]

/-- In a quasisimple group, a proper subnormal subgroup lies in the center. -/
theorem subnormal_le_center_of_quasisimple [Group.IsPerfect G]
    [IsSimpleGroup (G ⧸ center G)] {N : Subgroup G} (hs : N.IsSubnormal) (hn : N ≠ ⊤) :
    N ≤ center G := by
  let q := QuotientGroup.mk' (center G)
  obtain h | h := (hs.map (QuotientGroup.mk'_surjective (center G))).eq_bot_or_top_of_isSimpleGroup
    (inferInstance : IsSimpleGroup (G ⧸ center G))
  · intro x hx
    apply (QuotientGroup.eq_one_iff x).mp
    have hm := mem_map_of_mem q hx
    exact (show q x ∈ (⊥ : Subgroup (G ⧸ center G)) from h ▸ hm)
  · exact (hn (perfect_lift_center N h)).elim

private theorem exists_normal_over {U B : Subgroup G} (hs : U.IsSubnormal)
    (hUB : U ≤ B) (hneq : ¬ B ≤ U) :
    ∃ N : Subgroup G, U ≤ N ∧ N < B ∧ B ≤ normalizer (N : Set G) ∧ (N.subgroupOf B).Normal := by
  have hn : U.subgroupOf B ≠ ⊤ := fun h => hneq (subgroupOf_eq_top.mp h)
  obtain ⟨A, hA, hUA, hlt⟩ := (hs.subgroupOf (K := B)).exists_normal_and_le_and_lt_top_of_ne hn
  let N := A.map B.subtype
  have hNB : N < B := by
    simpa only [Subgroup.map_top, range_subtype] using (map_subtype_lt_map_subtype (G' := B)).2 hlt
  have hBN : B ≤ normalizer (N : Set G) := by
    have he := le_normalizer_map (H := A) B.subtype
    rwa [normalizer_eq_top_iff.mpr hA, Subgroup.map_top, range_subtype] at he
  refine ⟨N, ?_, hNB, hBN, (normal_subgroupOf_iff_le_normalizer hNB.le).mpr hBN⟩
  simpa only [map_subgroupOf_eq_of_le hUB] using map_mono (f := B.subtype) hUA

/-- A component centralizes each subnormal subgroup that does not contain it. -/
theorem component_commutator_of_not_le [Finite G] {K U : Subgroup G} (hK : IsComponentOf K)
    (hU : U.IsSubnormal) (hne : ¬ K ≤ U) : ⁅K,U⁆ = ⊥ := by
  classical
  obtain ⟨hsK, hperf, hsimple⟩ := hK
  suffices step : ∀ B : Subgroup G, B.IsSubnormal → K ≤ B → ∀ U : Subgroup G,
      U.IsSubnormal → U ≤ B → ¬ K ≤ U → ⁅K,U⁆ = ⊥ from
    step ⊤ IsSubnormal.top le_top U hU le_top hne
  intro B
  induction B using WellFoundedLT.induction with
  | ind B ih =>
    intro hsB hkB U hsU hUB hne
    by_cases hBK : B ≤ K
    · have huK := hUB.trans hBK
      have h := subnormal_le_center_of_quasisimple (G := K) hsU.subgroupOf
        (fun ht => hne (subgroupOf_eq_top.mp ht))
      rw [commutator_comm, commutator_eq_bot_iff_le_centralizer]
      intro u hu
      apply mem_centralizer_iff.mpr
      intro k hk
      exact congrArg Subtype.val (mem_center_iff.mp (h (show (⟨u, huK hu⟩ : K) ∈
        U.subgroupOf K from hu)) ⟨k,hk⟩)
    obtain ⟨M, hKM, hMB, hnM, hMn⟩ := exists_normal_over hsK hkB hBK
    have hsM := IsSubnormal.step M B hMB.le hsB hMn
    have normal_case (N : Subgroup G) (hsN : N.IsSubnormal) (hNB : N ≤ B)
        (hNorm : B ≤ normalizer (N : Set G)) (hKN : ¬ K ≤ N) : ⁅K,N⁆ = ⊥ := by
      let W := ⁅K,N⁆
      have hwN : W ≤ N := le_normalizer_iff_commutator_le_right.mp (hkB.trans hNorm)
      have hwM : W ≤ M := (commutator_mono_left hKM).trans
        (le_normalizer_iff_commutator_le_left.mp (hNB.trans hnM))
      have hsW := IsSubnormal.step W N hwN hsN <|
        (normal_subgroupOf_iff_le_normalizer hwN).mpr (normalizer_commutator_ge_right K N)
      have hc := ih M hMB hsM hKM W hsW hwM (fun h => hKN (h.trans hwN))
      have h1 : ⁅⁅K,N⁆,K⁆ = ⊥ := (commutator_comm _ _).trans hc
      have h2 : ⁅⁅N,K⁆,K⁆ = ⊥ := by rwa [commutator_comm N K]
      have h3 := commutator_commutator_eq_bot_of_rotate h1 h2
      rwa [Subgroup.isPerfect_iff.mp hperf] at h3
    obtain ⟨N, hUN, hNB, hBN, hNn⟩ := exists_normal_over hsU hUB (fun h => hne (hkB.trans h))
    have hsN := IsSubnormal.step N B hNB.le hsB hNn
    by_cases hKN : K ≤ N
    · exact ih N hNB hsN hKN U hsU hUN hne
    · exact le_bot_iff.mp ((commutator_mono_right hUN).trans (normal_case N hsN hNB.le hBN hKN).le)

/-- The intrinsic components of a finite group commute pairwise. -/
theorem distinct_components_commute [Finite G] {K U : Subgroup G} (hK : IsComponentOf K)
    (hU : IsComponentOf U) (hne : K ≠ U) : ⁅K,U⁆ = ⊥ := by
  by_cases h : K ≤ U
  · rw [commutator_comm]
    exact component_commutator_of_not_le hU hK.1 (fun h' => hne (le_antisymm h h'))
  · exact component_commutator_of_not_le hK hU.1 h

/-- A frame conjugate of an embedded component is again an intrinsic component of G. -/
theorem frame_conjugate_isComponent {A : Subgroup G} {H : Subgroup A} (hH : IsComponentOf H)
    (F : S3Frame G) (hA : IsTriality F A) {s : G} (hs : s ∈ closure {F.ρ,F.σ}) :
    ∃ J : Subgroup A, IsComponentOf J ∧
      componentConjugate (H.map A.subtype) s = J.map A.subtype := by
  have hnorm : closure {F.ρ,F.σ} ≤ nrm A := by
    rw [Subgroup.closure_le]
    rintro g (rfl | hg)
    · exact ρ_mem_nrmG F A hA
    · exact Set.mem_singleton_iff.mp hg ▸ σ_mem_nrmG F A hA
  let t : nrm A := ⟨s,hnorm hs⟩
  let e := A.normalizerMonoidHom t⁻¹
  refine ⟨H.map e.toMonoidHom, hH.map_equiv e, ?_⟩
  rw [componentConjugate, Subgroup.comap_equiv_eq_map_symm', Subgroup.map_map, Subgroup.map_map]
  congr 1
  ext x
  change s⁻¹ * x.val * s = s⁻¹ * x.val * (s⁻¹)⁻¹
  rw [inv_inv]

/-- Distinct members of a frame orbit commute as actual subgroups of the ambient group. -/
theorem frame_conjugates_commute [Finite G] {A : Subgroup G} {H : Subgroup A}
    (hH : IsComponentOf H) (F : S3Frame G) (hA : IsTriality F A) {s t : G}
    (hs : s ∈ closure {F.ρ,F.σ}) (ht : t ∈ closure {F.ρ,F.σ})
    (hne : componentConjugate (H.map A.subtype) s ≠ componentConjugate (H.map A.subtype) t) :
    ⁅componentConjugate (H.map A.subtype) s, componentConjugate (H.map A.subtype) t⁆ = ⊥ := by
  obtain ⟨J,hJ,hjs⟩ := frame_conjugate_isComponent hH F hA hs
  obtain ⟨K,hK,hkt⟩ := frame_conjugate_isComponent hH F hA ht
  rw [hjs,hkt] at hne ⊢
  rw [← Subgroup.map_commutator, distinct_components_commute hJ hK (fun eq => hne (eq ▸ rfl)),
    Subgroup.map_bot]

end Doro
