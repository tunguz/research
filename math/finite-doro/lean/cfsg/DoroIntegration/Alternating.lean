import DoroIntegration.FamilyEntry
import CFSG.Permutation.AlternatingAutomorphism.Conjugation
import CFSG.LocalAnalysis.ComponentClassification.CatalogueSchreierAlternatingSixCount
import CFSG.LocalAnalysis.ComponentClassification.CatalogueSchreierAlternatingSmallOrders

/-!
# Alternating entries in the classification list

We use AxiomMath's permutation-conjugation theorem away from degree
six and its separate automorphism count in degree six. This only needs
the local alternating-group files, independently of the full classification.
-/

namespace Doro

open CFSG.ComponentClassification.CatalogueSchreierAlternating

/-- A small outer group is abelian, so one can take the inner group as D. -/
theorem familyEntry_of_outer_le_four (B : Type) [Group B]
    (h : ∀ [Finite B] [IsSimpleGroup B], ¬ IsMulCommutative B →
      (MulAut.conj : B →* MulAut B).range.index ≤ 4) : FamilyEntry B := by
  intro _ _ hn
  let I := (MulAut.conj : B →* MulAut B).range
  let _ : I.Normal := by
    constructor
    rintro _ ⟨g,rfl⟩ a
    refine ⟨a g, ?_⟩
    apply MulEquiv.ext
    intro y
    change a g * y * (a g)⁻¹ = a (g * a.symm y * g⁻¹)
    rw [map_mul, map_mul, map_inv, a.apply_symm_apply]
  have bound : Nat.card (MulAut B ⧸ I) ≤ 4 := h hn
  refine .inl ⟨I, inferInstance, commutative_of_card_le_four bound, .inl ?_⟩
  change ¬ 3 ∣ I.relIndex I
  rw [Subgroup.relIndex_self]
  decide

private theorem alternating_aut_card (n : ℕ) (hn : 5 ≤ n) :
    Nat.card (MulAut (alternatingGroup (Fin n))) ≤
      4 * Nat.card (alternatingGroup (Fin n)) := by
  by_cases hsix : n = 6
  · subst n
    rw [DegreeSix.card_alternating_six]
    exact DegreeSix.automorphism_card_le
  have h : n = 5 ∨ 7 ≤ n := by omega
  let _ : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
  have onto : Function.Surjective
      (MulAut.conjNormal : Equiv.Perm (Fin n) →* MulAut (alternatingGroup (Fin n))) := by
    intro f
    obtain ⟨p,hp⟩ := CFSG.AlternatingAutomorphism.exists_perm_conj_of_degree_eq_five_or_seven_le h f
    exact ⟨p,MulEquiv.ext (fun x => Subtype.ext (hp x).symm)⟩
  have hcard := Nat.card_le_card_of_surjective _ onto
  rw [← two_mul_nat_card_alternatingGroup] at hcard
  omega

theorem familyEntry_alternating (n : ℕ) (hn : 5 ≤ n) :
    FamilyEntry (alternatingGroup (Fin n)) := by
  apply familyEntry_of_outer_le_four
  intro _ _ _
  let G := alternatingGroup (Fin n)
  have center : Subgroup.center G = ⊥ :=
    alternatingGroup.center_eq_bot (by simp; omega)
  have inj : Function.Injective (MulAut.conj : G →* MulAut G) := by
    apply (MonoidHom.ker_eq_bot_iff _).mp
    apply bot_unique
    intro g hg
    rw [← center, Subgroup.mem_center_iff]
    intro y
    have e : MulAut.conj g = 1 := hg
    exact (mul_inv_eq_iff_eq_mul.mp (DFunLike.congr_fun e y)).symm
  have eq := (MulAut.conj : G →* MulAut G).range.index_mul_card
  rw [← Nat.card_congr (MonoidHom.ofInjective inj).toEquiv] at eq
  apply Nat.le_of_mul_le_mul_right _ (Nat.card_pos (α := G))
  rw [eq]
  exact alternating_aut_card n hn

end Doro
