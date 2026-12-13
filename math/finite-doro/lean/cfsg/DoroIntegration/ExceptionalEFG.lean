import DoroIntegration.ExceptionalBase
import DoroIntegration.AdjointModel
import DoroBridge.EvenBridgeG2
import DoroBridge.EvenBridgeE6E7
import DoroBridge.EvenBridgeE8
import DoroBridge.EvenBridgeF4

/-! Transport the adjoint calculations to the TauCeti carriers. -/

namespace Doro.Imported

open TauCeti CFSG.TauCetiBridge CFSG.TauCetiBridge.DoroEven

theorem typeE7_entry (q : PrimePower) (hv : (LieTypeIndex.E7 q).Valid) :
    Entry (ValidLieTypeIndex.Group ⟨.E7 q,hv⟩) := by
  obtain ⟨K,_,_,_,⟨e⟩⟩ :=
    adjointModel .E7 LieTypeIndex.E7 untwistedBridge_E7 untwistedBridgeEven_E7 q hv
  exact entry_E78 (.inl rfl) e

theorem typeE8_entry (q : PrimePower) (hv : (LieTypeIndex.E8 q).Valid) :
    Entry (ValidLieTypeIndex.Group ⟨.E8 q,hv⟩) := by
  obtain ⟨K,_,_,_,⟨e⟩⟩ :=
    adjointModel .E8 LieTypeIndex.E8 untwistedBridge_E8 untwistedBridgeEven_E8 q hv
  exact entry_E78 (.inr rfl) e

theorem typeG2_entry (q : PrimePower) (hv : (LieTypeIndex.G2 q).Valid) :
    Entry (ValidLieTypeIndex.Group ⟨.G2 q,hv⟩) := by
  obtain ⟨K,_,_,hK,⟨e⟩⟩ :=
    adjointModel .G2 LieTypeIndex.G2 untwistedBridge_G2 untwistedBridgeEven_G2 q hv
  exact entry_G2 q.prime_p q.exponent_pos hK hv.1 e

theorem typeF4_entry (q : PrimePower) (hv : (LieTypeIndex.F4 q).Valid) :
    Entry (ValidLieTypeIndex.Group ⟨.F4 q,hv⟩) := by
  obtain ⟨K,_,_,hK,⟨e⟩⟩ :=
    adjointModel .F4 LieTypeIndex.F4 untwistedBridge_F4 untwistedBridgeEven_F4 q hv
  rw [q.card_def] at hK
  by_cases hp : q.p = 2
  · rw [hp] at hK
    let _ : CharP K 2 := CFSG.LocalAnalysis.ComponentInitial.finite_field_prime_power_characteristic
      Nat.prime_two q.exponent_pos hK
    let _ : CharP K CFSG.LieType.Ree.ReeTag.F4.prime := (inferInstance : CharP K 2)
    obtain ⟨_,_,⟨φ,_,_,hk⟩,_⟩ :=
      CFSG.LieType.Chevalley.DoroF4.even_F4_exact_automorphism_normal_form q.exponent_pos K hK
    exact entry_of_aut_kernel e φ (fun a b => mul_comm a b) hk
  exact entry_odd_F4_G2 q.prime_p hp q.exponent_pos hK (.inl rfl) e

end Doro.Imported
