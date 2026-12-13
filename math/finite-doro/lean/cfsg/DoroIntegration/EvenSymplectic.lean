import DoroIntegration.Symplectic
import CFSG.RankThree.PartTwo.Census.Carrier.SpinBBridge

/-! # The characteristic-two symplectic groups listed under type B -/

namespace Doro.Imported

open TauCeti CFSG.RankThree.PartOne.OutStructure

theorem symplectic_typeB (r : ℕ) (q : PrimePower) (hv : (LieTypeIndex.B r q).Valid)
    (hp : q.p = 2) (hr : 3 ≤ r) :
    OutPNice 3 (ValidLieTypeIndex.Group ⟨.B r q,hv⟩) := by
  let i : ValidLieTypeIndex := ⟨.B r q,hv⟩
  let _ := CFSG.QuasithinUnique.SQTK.finite_validIndex_fixedField i
  exact OutPNice.of_mulEquiv
    (CFSG.RankThree.PartTwo.Census.Carrier.SpinB.typeBGroupEquivStatedProj r q hv hp hr)
    (symplectic_outPNice _ hr)

end Doro.Imported
