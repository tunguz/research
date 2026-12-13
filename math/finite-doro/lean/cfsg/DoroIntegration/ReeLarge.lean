import DoroIntegration.Screen
import DoroIntegration.ReeIndex
import CFSG.LocalAnalysis.ComponentClassification.UnbalancedCatalogLargeReeModel

/-!
# The large Ree family

For m ≥ 1 the native fixed group is perfect and centerless and its outer
group is cyclic. Apply the comparison to the simple catalogue carrier,
then take the inner automorphisms as the diagonal subgroup.
-/

namespace Doro.Imported

open TauCeti CFSG.LieType.Ree
open CFSG.ComponentClassification.OuterAutomorphisms (Outer inner)

private theorem largeRee_native (K : Type) [Field K] [Finite K] [CharP K 2]
    (n : ℕ) (hn : 1 ≤ n) (hK : Nat.card K = 2 ^ (2 * n + 1)) :
    Nontrivial (FixedPointCandidate (reeNativeF K n)) ∧
      IsCyclic (Outer (FixedPointCandidate (reeNativeF K n))) := by
  have model : CFSG.Blueprint.ReeTitsModel (FixedPointCandidate (reeNativeF K n))
      .twistedF4 2 (2 * n + 1) :=
    ⟨⟨Nat.prime_two, by omega, ⟨rfl, rfl, ⟨n, rfl⟩, by omega⟩⟩,
      n, rfl, ⟨K, inferInstance, inferInstance, hK, ⟨(reeNativeModelEquiv n).symm⟩⟩⟩
  obtain ⟨-, -, -, cyclic, -, -, iso⟩ :=
    CFSG.ComponentClassification.UnbalancedCatalog.large_Ree_model_field_outer_group_and_inner_involutions
      _ _ _ model
  let _ : CharP K ReeTag.F4.prime := ‹CharP K 2›
  obtain ⟨⟨e⟩,-⟩ := iso n K rfl hK ⟨(reeNativeModelEquiv n).symm⟩
  let _ := ReeTag.nontrivial_reeGamma (t := ReeTag.F4) (K := K) (a := n)
  exact ⟨e.symm.injective.nontrivial, cyclic⟩

private theorem largeRee_outer (d : ReeF4LieIndex) (hm : 1 ≤ d.toSuzukiReeIndex.halfExponent)
    [IsSimpleGroup (FixedPointCandidate d.steinberg)]
    (hn : ¬ IsMulCommutative (FixedPointCandidate d.steinberg)) :
    IsCyclic (Outer (FixedPointCandidate d.steinberg)) := by
  obtain ⟨_,cyclic⟩ := largeRee_native d.1.fixedField _ hm (card_fixedField_reeF4 d)
  obtain ⟨e⟩ := ree_candidate_equiv d hn
  let f := CFSG.ComponentClassification.OuterAutomorphisms.equivalence e
  exact isCyclic_of_surjective f.symm.toMonoidHom f.symm.surjective

private theorem largeRee_entry (d : ReeF4LieIndex) (hm : 1 ≤ d.toSuzukiReeIndex.halfExponent) :
    Entry (FixedPointCandidate d.steinberg) := by
  left
  intro _ _ hn
  have := largeRee_outer d hm hn
  let B := FixedPointCandidate d.steinberg
  refine Or.inl ⟨inner B, inferInstance, ?_, Or.inl ?_⟩
  · change IsMulCommutative (Outer B)
    infer_instance
  · change ¬ 3 ∣ (inner B).relIndex (inner B)
    simp

theorem reeF4_entry (m : ℕ) (hv : (LieTypeIndex.reeF4 m).Valid) :
    Entry (ValidLieTypeIndex.Group ⟨.reeF4 m,hv⟩) := by
  let d := ReeF4LieIndex.of m hv
  have hm : 1 ≤ m := (LieTypeIndex.inStandardRange_iff _).1 ((LieTypeIndex.valid_iff _).1 hv).1
  have hhalf : d.toSuzukiReeIndex.halfExponent = m := SuzukiReeIndex.halfExponent_reeF4 m hv
  unfold ValidLieTypeIndex.Group
  rw [ValidLieTypeIndex.steinberg_reeF4]
  exact largeRee_entry d (hhalf.symm ▸ hm)

end Doro.Imported
