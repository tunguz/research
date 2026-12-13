import DoroIntegration.SplitOrthogonal
import CFSG.RankThree.PartTwo.Census.Carrier.SpinTDOdd

/-! Apply the minus-type test on the actual group, including in characteristic two. -/

namespace Doro.Imported

open TauCeti

theorem twisted_typeD (r : ℕ) (q : PrimePower) (hv : (LieTypeIndex.twistedD r q).Valid) :
    Entry (ValidLieTypeIndex.Group ⟨.twistedD r q,hv⟩) :=
  orthogonal_minus_entry
    (CFSG.RankThree.PartTwo.Census.statedClassicalModel_typeTwistedD r q hv (MulEquiv.refl _))

end Doro.Imported
