import DoroPilot.SimpleGroupScreen

/-!
# Separating the classification list from the automorphism tables

The list is a parameter. This lets a proof of the classification supply only
an isomorphism to a listed carrier. Ordinary information about automorphisms
and conjugacy classes is needed just for the carriers on that list.
-/

namespace Doro

variable {ι : Type*}

/-- The universe-zero form of TauCeti's `ClassificationStatement` with the
indexed groups supplied as a parameter. No converse about the list is needed. -/
def ClassificationStatement (G : ι → Type) [∀ i, Group (G i)] : Prop :=
  ∀ (B : Type) [Group B] [Finite B] [IsSimpleGroup B], ∃ i, Nonempty (B ≃* G i)

/-- For Lie type away from split D₄ take `D` to be the inner-diagonal group.
For an abelian outer group take the inner group. On a D₄ entry we need the
isomorphism from our concrete projective group to the listed model. -/
def SimpleFamilyData (G : ι → Type) [∀ i, Group (G i)] : Prop :=
  ∀ i, ∀ [Finite (G i)] [IsSimpleGroup (G i)], ¬ IsMulCommutative (G i) →
    (∃ D : Subgroup (MulAut (G i)), ∃ _ : D.Normal, IsMulCommutative (MulAut (G i) ⧸ D) ∧
      (¬ 3 ∣ (MulAut.conj : G i →* MulAut (G i)).range.relIndex D ∨
        ∀ a ∈ D, ∀ x : G i, orderOf x = 2 → IsConj (a x) x)) ∨
    ∃ (F : Type) (_ : Field F) (_ : Finite F), Nonempty (D4.Projective F ≃* G i)

private theorem inner_map_congr {A B : Type} [Group A] [Group B] (e : A ≃* B) :
    (MulAut.conj : A →* MulAut A).range.map (MulAut.congr e).toMonoidHom =
      (MulAut.conj : B →* MulAut B).range := by
  have h (x : A) : (MulAut.congr e).toMonoidHom (MulAut.conj x) = MulAut.conj (e x) := by
    ext y
    change e (x * e.symm y * x⁻¹) = e x * y * (e x)⁻¹
    rw [map_mul, map_mul, map_inv, e.apply_symm_apply]
  apply le_antisymm
  · rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨e x, (h x).symm⟩
  · rintro _ ⟨y, rfl⟩
    obtain ⟨x, rfl⟩ := e.surjective y
    exact ⟨_, ⟨x, rfl⟩, h x⟩

/-- Transport the ordinary branch data from a listed group to an arbitrary
finite simple group. No triality action is used in this passage. -/
theorem simpleGroupTable_of_classification {G : ι → Type} [∀ i, Group (G i)]
    (h : ClassificationStatement G) (data : SimpleFamilyData G) : SimpleGroupTable := by
  intro B _ _ _ hn
  obtain ⟨i, ⟨f⟩⟩ := h B
  let e := f.symm
  let _ : Finite (G i) := Finite.of_equiv B f.toEquiv
  let _ : IsSimpleGroup (G i) := e.isSimpleGroup
  rcases data i (fun hc => hn (e.isMulCommutative.mp hc)) with
    ⟨D, hD, ab, hd⟩ | ⟨F, _, _, ⟨m⟩⟩
  · let φ := (MulAut.congr e).toMonoidHom
    have derived : commutator (MulAut B) ≤ D.map φ := by
      rw [← map_commutator_of_surjective (f := φ) (MulAut.congr e).surjective]
      exact Subgroup.map_mono (Subgroup.Normal.quotient_commutative_iff_commutator_le.mp ab)
    rcases hd with index | classes
    · refine Or.inl ⟨_, derived, ?_⟩
      rw [← inner_map_congr e, Subgroup.relIndex_map_map_of_injective _ _
        (f := φ) (MulAut.congr e).injective]
      exact index
    · refine Or.inr (Or.inl ⟨_, derived, ?_⟩)
      rintro _ ⟨a, ha, rfl⟩ x hx
      obtain ⟨y, rfl⟩ := e.surjective x
      rw [e.orderOf_eq] at hx
      change IsConj (e (a (e.symm (e y)))) (e y)
      rw [e.symm_apply_apply]
      exact e.toMonoidHom.map_isConj (classes a ha y hx)
  · exact Or.inr (Or.inr ⟨F, inferInstance, inferInstance, ⟨m.trans e⟩⟩)

end Doro
