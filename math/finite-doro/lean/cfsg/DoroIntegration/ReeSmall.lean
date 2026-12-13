import DoroIntegration.Screen
import CFSG.Adapters.TauCetiExceptional.ReeBridge
import CFSG.LieType.Ree.SmallReeModelSchreier
import CFSG.LocalAnalysis.ComponentClassification.LiteratureLocalSmallReeOuter

/-! # The small Ree family

The actual TauCeti carrier is a derived central quotient of the fixed group.
For an admissible parameter the fixed group is perfect and centerless, and
its outer group is cyclic of order the field degree.
-/

namespace Doro.Imported

open TauCeti CFSG.LieType.Ree CFSG.LieType.Ree.ReeTag
open CFSG.TauCetiBridge CFSG.RankThree.PartOne.OutStructure

theorem reeG2_entry (m : ℕ) (hv : (LieTypeIndex.reeG2 m).Valid) :
    Entry (ValidLieTypeIndex.Group ⟨.reeG2 m,hv⟩) := by
  have hm : 1 ≤ m := hv.1
  let K := ↥(ValidLieTypeIndex.fixedField ⟨.reeG2 m,hv⟩)
  let _ : Finite K := CFSG.TauCetiBridge.Ree.finite_fixedField_reeG2 m hv
  have hK : Nat.card K = 3 ^ (2 * m + 1) := CFSG.TauCetiBridge.Ree.card_fixedField_reeG2 m hv
  let _ := Fintype.ofFinite K
  let _ : CharP K G2.prime := charP_of_card_eq_prime_pow (f := 2 * m + 1) (by
    rw [← Nat.card_eq_fintype_card, hK]
    rfl)
  obtain ⟨f⟩ := reeG2Bridge m hv K hK
  obtain ⟨j⟩ := nonempty_derivedCentralQuotient_mulEquiv_reeGamma_G2 hm hK
  have e : ValidLieTypeIndex.Group ⟨.reeG2 m,hv⟩ ≃*
      CFSG.Blueprint.DerivedCentralQuotient (G2.reeGamma K m) :=
    f.symm.trans (by rw [reeGamma_eq_reeFixedGroup]; exact MulEquiv.refl _)
  have := CFSG.LieType.Chevalley.finite_modGL (τ := G2.tag) (K := K)
  apply entry_of_outPNice
  apply OutPNice.of_mulEquiv (e.trans j)
  exact outPNice_of_isCyclic_outer Nat.prime_three
    (CFSG.ComponentClassification.LiteratureLocal.SmallRee.outer_reeGamma_cyclic hm hK).1

end Doro.Imported
