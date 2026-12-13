import DoroIntegration.E6Fusion
import DoroIntegration.OuterCriterion
import CFSG.LieType.Chevalley.TwistedE6NormalForm
import CFSG.Adapters.TauCetiExceptional.TwistedE6Push

/-! # The diagonal kernel for ²E₆

Use the field projection on the finite root group in the all-characteristic
normal form. This leaves just the action of compatible diagonals.
-/

namespace Doro.Imported

open TauCeti CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley
open CFSG.LocalAnalysis.ComponentInitial
open CFSG.ComponentClassification.OuterAutomorphisms (inner Outer)

theorem twistedE6_model (q : PrimePower) (hv : (LieTypeIndex.twistedE6 q).Valid)
    (bridge : ∀ (K : Type) [Field K] [Finite K], Nat.card K = q.card ^ 2 →
      ∀ σ : K →+* K, (∀ x, σ x = x ^ q.card) →
        Nonempty (CFSG.Blueprint.DerivedCentralQuotient (twistedFixedGroup TwistTag.E6 K σ) ≃*
          ValidLieTypeIndex.Group ⟨.twistedE6 q, hv⟩)) :
    ∃ (K : Type) (_ : Field K) (_ : Finite K) (σ : K ≃+* K),
      Nat.card K = q.card ^ 2 ∧ (∀ c, σ c = c ^ q.card) ∧
      Nonempty (ValidLieTypeIndex.Group ⟨.twistedE6 q,hv⟩ ≃* twistedE6RootGroup K σ) ∧
      ∃ Φ : Outer (twistedE6RootGroup K σ) →* RingAut K, Φ.ker =
        ((QuotientGroup.mk' (twistedE6Inn K σ)).comp
          (compatDiagAutHom TwistTag.E6 K σ.toRingHom)).range := by
  let _ : Fact q.p.Prime := ⟨q.prime_p⟩
  let K := GaloisField q.p (q.exponent * 2)
  have hK : Nat.card K = q.card ^ 2 := by
    dsimp [K]
    rw [GaloisField.card _ _ (by have := q.exponent_pos; omega), pow_mul, q.card_def]
  obtain ⟨σ,hσ,-⟩ := finite_graph_field_parameter_fields TwistTag.E6
    q.prime_p q.exponent_pos K hK
  obtain ⟨e⟩ := bridge K hK σ.toRingHom hσ
  obtain ⟨-, -, -, -, -, -, -, -, ⟨Θ, -, -, hΘker, -⟩, -, -, -, ⟨E⟩, -⟩ :=
    twisted_E6_all_characteristic_exact_automorphism_normal_form
      q.prime_p q.exponent_pos K hK σ hσ
  have hi : twistedE6Inn K σ ≤ Θ.ker := by rw [hΘker]; exact le_sup_left
  refine ⟨K,inferInstance,inferInstance,σ,hK,hσ,⟨e.symm.trans E⟩,
    QuotientGroup.lift _ Θ hi, ?_⟩
  rw [QuotientGroup.ker_lift, hΘker, Subgroup.map_sup, QuotientGroup.map_mk'_self,
    bot_sup_eq, MonoidHom.range_comp]

end Doro.Imported
