import DoroPilot.SimpleGroupList

/-! # The ordinary automorphism data for one indexed simple group -/

namespace Doro

/-- The proposition required at one entry of `SimpleFamilyData`. -/
def FamilyEntry (B : Type) [Group B] : Prop :=
  ∀ [Finite B] [IsSimpleGroup B], ¬ IsMulCommutative B →
    (∃ D : Subgroup (MulAut B), ∃ _ : D.Normal, IsMulCommutative (MulAut B ⧸ D) ∧
      (¬ 3 ∣ (MulAut.conj : B →* MulAut B).range.relIndex D ∨
        ∀ a ∈ D, ∀ x : B, orderOf x = 2 → IsConj (a x) x)) ∨
    ∃ (F : Type) (_ : Field F) (_ : Finite F), Nonempty (D4.Projective F ≃* B)

theorem familyData_iff_entries {ι : Type*} (G : ι → Type) [∀ i, Group (G i)] :
    SimpleFamilyData G ↔ ∀ i, FamilyEntry (G i) := Iff.rfl

theorem familyEntry_cyclic (p : ℕ) : FamilyEntry (Multiplicative (ZMod p)) := by
  intro _ _ hn
  exact (hn inferInstance).elim

end Doro
