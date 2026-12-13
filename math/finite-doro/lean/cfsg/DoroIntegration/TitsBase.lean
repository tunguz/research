import CFSG.LieType.Simplicity.TitsModel
import TauCeti.GroupTheory.FixedPointCandidate

/-! # The native Ree fixed point candidate, including the parameter for the Tits group

The equality of fixed subgroups identifies the two derived central quotients.
At the smallest field the upstream Tits simplicity theorem gives nontriviality
of that quotient before any comparison with the catalogue is made.
-/

namespace Doro.Imported

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Ree TauCeti

noncomputable abbrev reeNativeF (K : Type) [Field K] [Finite K] [CharP K 2] (m : ℕ) :
    adjointGroup .F4 K →* adjointGroup .F4 K :=
  haveI : CharP K ReeTag.F4.prime := ‹CharP K 2›
  (ReeTag.F4.reeAut K m).toMonoidHom

noncomputable def reeNativeModelEquiv {K : Type} [Field K] [Finite K] [CharP K 2] (m : ℕ) :
    CFSG.Blueprint.DerivedCentralQuotient
        (reeFixedGroup .F4 K reeF4Perm fun i => if i ∈ reeF4Long then 2 ^ m else 2 ^ (m + 1)) ≃*
      FixedPointCandidate (reeNativeF K m) := by
  have : CharP K ReeTag.F4.prime := ‹CharP K 2›
  have hf : reeFixedGroup .F4 K reeF4Perm
        (fun i => if i ∈ reeF4Long then 2 ^ m else 2 ^ (m + 1)) =
      (fixedSubgroup (reeNativeF K m)).map (adjointGroup .F4 K).subtype :=
    (exceptional_reeFixedGroup_eq .F4 K m).2.2
  exact CFSG.LieType.BorelTits.derivedCentralQuotientEquiv _
    ((MulEquiv.subgroupCongr hf).trans
      ((fixedSubgroup (reeNativeF K m)).equivMapOfInjective _ Subtype.val_injective).symm)

theorem tits_nontrivial (K : Type) [Field K] [Finite K] [CharP K 2] (hK : Nat.card K = 2) :
    Nontrivial (FixedPointCandidate (reeNativeF K 0)) := by
  have : CharP K ReeTag.F4.prime := ‹CharP K 2›
  exact ((CFSG.LieType.Simplicity.titsData K hK).isQuasisimple hK).2.1.toNontrivial

end Doro.Imported
