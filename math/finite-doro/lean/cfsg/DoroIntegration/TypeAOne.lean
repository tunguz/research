import DoroIntegration.PSLTwo
import TauCeti.GroupTheory.SpecificGroups.CFSG.BasicProperties.TypeA

/-! # The rank-one linear entry of the TauCeti catalogue -/

namespace Doro.Imported

open TauCeti
open scoped MatrixGroups commutatorElement

private theorem fusion_of_pslTwo {K : Type*} [Field K] [Finite K]
    {B : Type*} [Group B] (e : PSL(2, K) ≃* B) (x y : B)
    (hx : orderOf x = 2) (hy : orderOf y = 2) : IsConj x y := by
  have h := pslTwo_involutions_conjugate (e.symm x) (e.symm y)
    ((e.symm.orderOf_eq x).trans hx) ((e.symm.orderOf_eq y).trans hy)
  have r : IsConj (e (e.symm x)) (e (e.symm y)) := e.toMonoidHom.map_isConj h
  simpa only [e.apply_symm_apply] using r

theorem typeAOne_involutions_conjugate (q : PrimePower) (hv : (LieTypeIndex.A 1 q).Valid) :
    ∀ x y : ValidLieTypeIndex.Group ⟨.A 1 q,hv⟩, orderOf x = 2 → orderOf y = 2 → IsConj x y := by
  unfold ValidLieTypeIndex.Group
  rw [ValidLieTypeIndex.steinberg_A, GraphTwistedIndex.steinberg_A]
  exact fusion_of_pslTwo (TypeALieIndex.projectiveSpecialLinearEquivGroup 1 q hv)

theorem linear_typeA_one (q : PrimePower) (hv : (LieTypeIndex.A 1 q).Valid) :
    ∀ ρ σ : MulAut (ValidLieTypeIndex.Group ⟨.A 1 q,hv⟩), ⁅σ,ρ⁆ = ρ →
      ∀ t, orderOf t = 2 → IsConj ((ρ*ρ) t) t := by
  intro ρ _ _ t ht
  exact typeAOne_involutions_conjugate q hv _ _ (((ρ*ρ).orderOf_eq t).trans ht) ht

end Doro.Imported
