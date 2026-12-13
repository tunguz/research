import DoroIntegration.TitsPermutation
import DoroIntegration.TitsClasses
import DoroIntegration.ReeIndex
import DoroIntegration.TwoClasses

/-!
# The Tits entry

Pass from the indexed fixed-point candidate to the permutation model.
The Sylow certificate covers its involutions by two conjugacy classes.
Every order-three automorphism therefore fixes each involution class.
-/

namespace Doro.Imported

open TauCeti

private theorem entry_of_two_representatives {B C : Type} [Group B] [Group C]
    (e : B ≃* C) (u v : C) (h : ∀ x : C, orderOf x = 2 → IsConj u x ∨ IsConj v x) :
    Entry B := by
  have cover (x : B) (hx : orderOf x = 2) :
      IsConj (e.symm u) x ∨ IsConj (e.symm v) x := by
    have lift (t : C) (ht : IsConj t (e x)) : IsConj (e.symm t) x := by
      have hl : IsConj (e.symm t) (e.symm (e x)) := e.symm.toMonoidHom.map_isConj ht
      rwa [e.symm_apply_apply] at hl
    exact (h (e x) (by rwa [e.orderOf_eq])).imp (lift _) (lift _)
  apply entry_of_two_classes
  intro a b c ha hb hc
  rcases cover a ha with a₁ | a₂
  · rcases cover b hb with b₁ | b₂
    · exact .inl (a₁.symm.trans b₁)
    · exact .inr ((cover c hc).imp a₁.symm.trans b₂.symm.trans)
  · rcases cover b hb with b₁ | b₂
    · exact .inr ((cover c hc).symm.imp a₂.symm.trans b₁.symm.trans)
    · exact .inl (a₂.symm.trans b₂)

private theorem entry_of_tits_index (d : TitsLieIndex) :
    Entry (FixedPointCandidate d.steinberg) := by
  by_cases h : IsSimpleGroup (FixedPointCandidate d.steinberg) ∧
      ¬ IsMulCommutative (FixedPointCandidate d.steinberg)
  · obtain ⟨hs, hn⟩ := h
    have hK : Nat.card d.1.fixedField = 2 := by
      rw [ValidLieTypeIndex.card_fixedField, d.fieldOrder_eq_two]
    obtain ⟨e⟩ := ree_tits_equiv d hn
    exact entry_of_two_representatives (e.trans (Tits.fixedToPerm d.1.fixedField hK))
      Tits.titsZD Tits.titsTD Tits.titsD_involution_conj
  · left
    intro _ hs hn
    exact (h ⟨hs, hn⟩).elim

theorem tits_entry (hv : LieTypeIndex.tits.Valid) :
    Entry (ValidLieTypeIndex.Group ⟨.tits, hv⟩) :=
  entry_of_tits_index TitsLieIndex.of

end Doro.Imported
