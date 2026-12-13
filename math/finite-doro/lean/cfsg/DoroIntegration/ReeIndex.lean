import DoroIntegration.ReeEmbedding

/-!
# Comparing TauCeti's Ree and Tits carriers with the native fixed groups

The index identities follow CFSG's Carrier.ReeF4Index. The identification
uses normality of the fixed subgroup and simplicity of the catalogue entry.
-/

namespace Doro.Imported

open TauCeti TauCeti.F4ShortRoot.PrimeField ReeEmbedding

private theorem reeRoots_reeF4 (d : ReeF4LieIndex) :
    ReeRoots d.toSuzukiReeIndex.halfExponent d.steinberg := by
  intro k u
  have hyy : ∀ t, d.halfFrobenius (d.halfFrobenius (rootSubgroupPoints
      (TauCeti.F4ShortRoot.isogenyReverse k) d.1.Closure (Multiplicative.ofAdd t))) =
        rootSubgroupPoints (TauCeti.F4ShortRoot.isogenyReverse k) d.1.Closure
          (Multiplicative.ofAdd (t ^ d.1.characteristic)) := fun t => by
    refine (d.halfFrobenius_halfFrobenius _).trans ?_
    rw [ReeF4LieIndex.primeFrobenius_def, frobenius_rootSubgroupPoints, toAdd_ofAdd, pow_one]
    exact congrArg (fun n => rootSubgroupPoints (TauCeti.F4ShortRoot.isogenyReverse k)
      d.1.Closure (Multiplicative.ofAdd (t ^ n))) d.characteristic_eq_two.symm
  have h := d.toSuzukiReeIndex.pow_fieldExponent_apply_pow (τ := d.halfFrobenius)
    (x := fun t => rootSubgroupPoints k d.1.Closure (Multiplicative.ofAdd t))
    (y := fun t => rootSubgroupPoints (TauCeti.F4ShortRoot.isogenyReverse k) d.1.Closure
      (Multiplicative.ofAdd t))
    (c := TauCeti.F4ShortRoot.isogenyExponent k)
    (fun t => by
      rw [ReeF4LieIndex.halfFrobenius_def]
      exact specialIsogeny_rootSubgroupPoints _ k (Multiplicative.ofAdd t)) hyy u
  rw [ReeF4LieIndex.steinberg_def]
  refine h.trans ?_
  exact congrArg (fun n => rootSubgroupPoints (TauCeti.F4ShortRoot.isogenyReverse k) d.1.Closure
    (Multiplicative.ofAdd (u ^ (n ^ d.toSuzukiReeIndex.halfExponent *
      TauCeti.F4ShortRoot.isogenyExponent k)))) d.characteristic_eq_two

private theorem reeRoots_tits (d : TitsLieIndex) : ReeRoots 0 d.steinberg := by
  intro k u
  rw [TitsLieIndex.steinberg_def, specialIsogeny_rootSubgroupPoints, pow_zero, one_mul]
  rfl

theorem card_fixedField_reeF4 (d : ReeF4LieIndex) :
    Nat.card d.1.fixedField = 2 ^ (2 * d.toSuzukiReeIndex.halfExponent + 1) := by
  rw [ValidLieTypeIndex.card_fixedField, d.fieldOrder_eq_two_pow,
    d.toSuzukiReeIndex.fieldExponent_eq_two_mul_halfExponent_add_one]

private theorem card_fixedField_tits (d : TitsLieIndex) : Nat.card d.1.fixedField = 2 := by
  rw [ValidLieTypeIndex.card_fixedField, d.fieldOrder_eq_two]


theorem ree_tits_equiv (d : TitsLieIndex) [IsSimpleGroup (FixedPointCandidate d.steinberg)]
    (hn : ¬ IsMulCommutative (FixedPointCandidate d.steinberg)) :
    Nonempty (FixedPointCandidate d.steinberg ≃* FixedPointCandidate (reeNativeF d.1.fixedField 0)) := by
  let _ := tits_nontrivial d.1.fixedField (card_fixedField_tits d)
  apply ReeEmbedding.compare (reeRoots_tits d) _ (card_fixedField_tits d) hn
  intro g
  rw [d.steinberg_steinberg, TitsLieIndex.frobenius_def]

theorem ree_candidate_equiv (d : ReeF4LieIndex)
    [Nontrivial (FixedPointCandidate (reeNativeF d.1.fixedField d.toSuzukiReeIndex.halfExponent))]
    [IsSimpleGroup (FixedPointCandidate d.steinberg)]
    (hn : ¬ IsMulCommutative (FixedPointCandidate d.steinberg)) :
    Nonempty (FixedPointCandidate d.steinberg ≃*
      FixedPointCandidate (reeNativeF d.1.fixedField d.toSuzukiReeIndex.halfExponent)) := by
  apply ReeEmbedding.compare (reeRoots_reeF4 d) _ (card_fixedField_reeF4 d) hn
  intro g
  rw [d.steinberg_steinberg, ReeF4LieIndex.frobenius_def,
    d.toSuzukiReeIndex.fieldExponent_eq_two_mul_halfExponent_add_one]

end Doro.Imported
