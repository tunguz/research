import CFSG.Adapters.TauCetiExceptional.Interface
import CFSG.Adapters.TauCetiExceptional.EvenInterface
import CFSG.LieType.Chevalley.AdjointCenter

/-! # Transport the untwisted catalogue entries to the adjoint models

AxiomMath's bridges use the quotient by the center. Its proof of trivial
center lets us apply statements on the adjoint group itself.
-/

namespace Doro.Imported

open TauCeti CFSG.TauCetiBridge CFSG.Blueprint CFSG.Blueprint.Chevalley

private theorem adjointModelOf (τ : Tag) (c : PrimePower → LieTypeIndex)
    (q : PrimePower) (hv : (c q).Valid)
    (bridge : ∀ (K : Type) [Field K] [Finite K], Nat.card K = q.card →
      Nonempty (AdjointQuotient τ K ≃* ValidLieTypeIndex.Group ⟨c q, hv⟩)) :
    ∃ (K : Type) (_ : Field K) (_ : Finite K), Nat.card K = q.card ∧
      Nonempty (ValidLieTypeIndex.Group ⟨c q, hv⟩ ≃* adjointGroup τ K) := by
  let _ : Fact q.p.Prime := ⟨q.prime_p⟩
  let K := GaloisField q.p q.exponent
  have hK : Nat.card K = q.card :=
    (GaloisField.card q.p q.exponent q.exponent_pos.ne').trans q.card_def.symm
  obtain ⟨e⟩ := bridge K hK
  have hZ := CFSG.LieType.Chevalley.center_adjointGroup_eq_bot (τ := τ) (K := K)
  exact ⟨K, inferInstance, inferInstance, hK,
    ⟨e.symm.trans ((QuotientGroup.quotientMulEquivOfEq hZ).trans QuotientGroup.quotientBot)⟩⟩

theorem adjointModelOdd (τ : Tag) (c : PrimePower → LieTypeIndex)
    (h : UntwistedBridge τ c) (q : PrimePower) (hv : (c q).Valid) (hp : q.p ≠ 2) :
    ∃ (K : Type) (_ : Field K) (_ : Finite K), Nat.card K = q.card ∧
      Nonempty (ValidLieTypeIndex.Group ⟨c q, hv⟩ ≃* adjointGroup τ K) :=
  adjointModelOf τ c q hv (h q hv hp)

theorem adjointModel (τ : Tag) (c : PrimePower → LieTypeIndex)
    (h : UntwistedBridge τ c) (he : Even.UntwistedBridgeEven τ c)
    (q : PrimePower) (hv : (c q).Valid) :
    ∃ (K : Type) (_ : Field K) (_ : Finite K), Nat.card K = q.card ∧
      Nonempty (ValidLieTypeIndex.Group ⟨c q, hv⟩ ≃* adjointGroup τ K) := by
  by_cases hp : q.p = 2
  · exact adjointModelOf τ c q hv (he q hv hp)
  · exact adjointModelOdd τ c h q hv hp

end Doro.Imported
