import DoroIntegration.Inner
import CFSG.LocalAnalysis.ComponentClassification.HarrisLit82T1POddOut
import CFSG.RankThree.PartTwo.Census.Carrier.SpinBOdd

/-! The automorphism commutator test for odd-characteristic B of rank at least three. -/

namespace Doro.Imported

open TauCeti
open CFSG.ComponentClassification.CatalogueBOrthogonalPointData
open CFSG.ClassicalGroups.Orthogonal
open CFSG.RankThree.PartTwo.Census

theorem odd_typeB (r : ℕ) (q : PrimePower) (hv : (LieTypeIndex.B r q).Valid)
    (hp : q.p ≠ 2) (hr : 3 ≤ r) : Entry (ValidLieTypeIndex.Group ⟨.B r q,hv⟩) := by
  obtain ⟨_, K, _, _, hK, ⟨e⟩⟩ := statedClassicalModel_typeB_odd r q hv hp hr (MulEquiv.refl _)
  have h2 : ringChar K ≠ 2 := by rw [ringChar_eq_of_card_eq q.prime_p q.exponent_pos hK]; exact hp
  exact entry_of_inner_commutators (coordinateOddWitnessEquiv K e)
    (CFSG.ComponentClassification.HarrisLit.T1.commutator_mem_inner_coordinateQuadOdd K r h2 hr)

end Doro.Imported
