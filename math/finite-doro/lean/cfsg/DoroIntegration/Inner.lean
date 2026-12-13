import DoroIntegration.Screen

/-! Transport the abelian outer automorphism test across a change of model. -/

namespace Doro.Imported

open scoped commutatorElement

theorem entry_of_inner_commutators {B C : Type} [Group B] [Group C] (e : B ≃* C)
    (h : ∀ a b : MulAut C, ⁅a,b⁆ ∈ (MulAut.conj : C →* MulAut C).range) :
    Entry B := by
  right
  intro r s _ he t _
  have hc := h (MulAut.congr e s) (MulAut.congr e r)
  rw [← map_commutatorElement, he] at hc
  obtain ⟨g,hg⟩ := hc
  have hh : MulAut.conj (e.symm g) = r := by
    apply (MulAut.congr e).injective
    rw [CFSG.ComponentClassification.OuterAutomorphisms.congr_conj, e.apply_symm_apply, hg]
  rw [← hh]
  exact (isConj_iff.mpr ⟨_,rfl⟩).symm

end Doro.Imported
