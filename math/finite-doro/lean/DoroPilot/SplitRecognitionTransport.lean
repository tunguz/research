import Mathlib.GroupTheory.SemidirectProduct

/-! # Recovering the two factors and their action from a split extension isomorphism -/

namespace Doro

private theorem equivalence_of_mapped_ranges {X Y G H : Type*} [Group X] [Group Y]
    [Group G] [Group H] (i : X →* G) (j : Y →* H) (hi : Function.Injective i)
    (hj : Function.Injective j) (e : G ≃* H) (he : i.range.map e.toMonoidHom = j.range) :
    ∃ u : X ≃* Y, ∀ x, j (u x) = e (i x) := by
  let q := ((MonoidHom.ofInjective hi).trans (e.subgroupMap i.range)).trans
    (MulEquiv.subgroupCongr he)
  exact ⟨q.trans (MonoidHom.ofInjective hj).symm,
    fun x => MonoidHom.apply_ofInjective_symm hj (q x)⟩

variable {X Y A C : Type*} [Group X] [Group Y] [Group A] [Group C]

/-- A split-extension isomorphism matching the bases and complements induces
isomorphisms on both factors which intertwine their conjugation actions. -/
theorem splitRecognition_transport (φ₁ : A →* MulAut X) (φ₂ : C →* MulAut Y)
    (e : X ⋊[φ₁] A ≃* Y ⋊[φ₂] C)
    (hbase : (SemidirectProduct.inl : X →* X ⋊[φ₁] A).range.map e.toMonoidHom =
      (SemidirectProduct.inl : Y →* Y ⋊[φ₂] C).range)
    (hcomp : (SemidirectProduct.inr : A →* X ⋊[φ₁] A).range.map e.toMonoidHom =
      (SemidirectProduct.inr : C →* Y ⋊[φ₂] C).range) :
    ∃ j : X ≃* Y, ∃ k : A ≃* C, ∀ a x, j (φ₁ a x) = φ₂ (k a) (j x) := by
  obtain ⟨j,hj⟩ := equivalence_of_mapped_ranges _ _ SemidirectProduct.inl_injective
    SemidirectProduct.inl_injective e hbase
  obtain ⟨k,hk⟩ := equivalence_of_mapped_ranges _ _ SemidirectProduct.inr_injective
    SemidirectProduct.inr_injective e hcomp
  refine ⟨j,k,fun a x => SemidirectProduct.inl_injective (φ := φ₂) ?_⟩
  rw [hj,SemidirectProduct.inl_aut,SemidirectProduct.inl_aut,map_mul,map_mul,
    ← hk,← hj,← hk,map_inv]

/-- Recovery of the unlabelled acting subgroup on the base. -/
theorem splitRecognition_actionRange (φ₁ : A →* MulAut X) (φ₂ : C →* MulAut Y)
    (e : X ⋊[φ₁] A ≃* Y ⋊[φ₂] C)
    (hbase : (SemidirectProduct.inl : X →* X ⋊[φ₁] A).range.map e.toMonoidHom =
      (SemidirectProduct.inl : Y →* Y ⋊[φ₂] C).range)
    (hcomp : (SemidirectProduct.inr : A →* X ⋊[φ₁] A).range.map e.toMonoidHom =
      (SemidirectProduct.inr : C →* Y ⋊[φ₂] C).range) :
    ∃ j : X ≃* Y, ∀ v : MulAut X,
      v ∈ φ₁.range ↔ ∃ c : C, v = (j.trans (φ₂ c)).trans j.symm := by
  obtain ⟨j,k,h⟩ := splitRecognition_transport φ₁ φ₂ e hbase hcomp
  have eq (a : A) : φ₁ a = (j.trans (φ₂ (k a))).trans j.symm := by
    apply MulEquiv.ext
    intro x
    exact j.symm_apply_eq.mpr (h a x).symm |>.symm
  refine ⟨j,fun v => ⟨?_,?_⟩⟩
  · rintro ⟨a,rfl⟩; exact ⟨k a,eq a⟩
  · rintro ⟨c,rfl⟩
    obtain ⟨a,rfl⟩ := k.surjective c
    exact ⟨a,eq a⟩

end Doro
