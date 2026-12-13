import DoroIntegration.Inner
import CFSG.LieType.Chevalley.EvenTrialityAutomorphismNormalForm
import CFSG.Adapters.TauCetiExceptional.TwistedD4Push
import DoroBridge.EvenD4

/-! # The twisted group ³D₄(q)

The two finite-field normal forms give the same conclusion. On the fixed
root group every automorphism commutator belongs to the kernel of the field
projection, which consists of inner automorphisms. The catalogue compares
with this group over the cubic extension of the parameter field.
-/

namespace Doro.Imported

open TauCeti CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley
open scoped commutatorElement

private theorem field_kernel_entry {B C K : Type} [Group B] [Group C] [Field K]
    (e : B ≃* C) (θ : MulAut C →* (K ≃+* K))
    (hθ : θ.ker = (MulAut.conj : C →* MulAut C).range) (hc : IsCyclic (K ≃+* K)) :
    Entry B := by
  have : IsMulCommutative (K ≃+* K) := IsCyclic.isMulCommutative
  apply entry_of_inner_commutators e
  intro a b
  rw [← hθ, MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
  exact mul_comm' _ _

theorem triality_typeD4 (q : PrimePower) (hv : (LieTypeIndex.trialityD4 q).Valid) :
    Entry (ValidLieTypeIndex.Group ⟨.trialityD4 q,hv⟩) := by
  have : Fact q.p.Prime := ⟨q.prime_p⟩
  let K := GaloisField q.p (q.exponent * 3)
  have hK : Nat.card K = q.card ^ 3 := by
    rw [GaloisField.card q.p (q.exponent * 3) (Nat.mul_ne_zero q.exponent_pos.ne' (by decide)),
      PrimePower.card_def, pow_mul]
  let σ := iterateFrobenius K q.p q.exponent
  have hs : ∀ x, σ x = x ^ q.card := by
    intro x
    rw [iterateFrobenius_def, PrimePower.card_def]
  let σe := RingEquiv.ofBijective σ ⟨σ.injective, Finite.surjective_of_injective σ.injective⟩
  by_cases hp : q.p = 2
  · obtain ⟨e⟩ := CFSG.TauCetiBridge.DoroEven.twistedBridgeEven_trialityD4 q hv hp K hK σ hs
    have hc2 : q.card = 2 ^ q.exponent := q.card_def.trans (by rw [hp])
    rw [hc2] at hK hs
    obtain ⟨_, _, ⟨θ, _, _, hθ, _⟩, hc, _, _, _, ⟨f⟩⟩ :=
      even_triality_exact_automorphism_normal_form q.exponent_pos K hK σe hs
    exact field_kernel_entry (e.symm.trans f) θ hθ hc
  · obtain ⟨e⟩ := CFSG.TauCetiBridge.Twisted.twistedBridge_trialityD4 q hv hp K hK σ hs
    obtain ⟨_, _, ⟨θ, _, _, hθ, _⟩, hc, _, _, _, ⟨f⟩⟩ :=
      odd_triality_exact_automorphism_normal_form q.prime_p hp q.exponent_pos K hK σe hs
    exact field_kernel_entry (e.symm.trans f) θ hθ hc

end Doro.Imported
