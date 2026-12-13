import DoroIntegration.FamilyEntry
import DoroPilot.D4StatedMatrix
import CFSG.RankThree.PartTwo.Census.Carrier.SpinDOdd

/-! The isomorphism from the actual TauCeti D₄ carrier to Doro's split model. -/

namespace Doro.Imported

open TauCeti

noncomputable def statedEquiv (F : Type) [Field F] :
    CFSG.Open.StatedProj (CFSG.Open.StatedOmega (CFSG.Open.StatedQuadPlus 4 F)) ≃*
      D4.Projective F :=
  D4.statedProjectiveEquiv F

noncomputable def typeD4Equiv (q : PrimePower) (hv : (LieTypeIndex.D 4 q).Valid) :
    ValidLieTypeIndex.Group ⟨.D 4 q,hv⟩ ≃*
      D4.Projective ↥(ValidLieTypeIndex.fixedField ⟨.D 4 q,hv⟩) :=
  (CFSG.RankThree.PartTwo.Census.Carrier.SpinD.typeDGroupEquivStatedProj_of_valid
    4 q hv).trans (statedEquiv _)

theorem familyEntry_typeD4 (q : PrimePower) (hv : (LieTypeIndex.D 4 q).Valid) :
    FamilyEntry (ValidLieTypeIndex.Group ⟨.D 4 q,hv⟩) := by
  intro _ _ _
  exact .inr ⟨_,inferInstance,CFSG.QuasithinUnique.SQTK.finite_validIndex_fixedField
    ⟨.D 4 q,hv⟩, ⟨(typeD4Equiv q hv).symm⟩⟩

end Doro.Imported
