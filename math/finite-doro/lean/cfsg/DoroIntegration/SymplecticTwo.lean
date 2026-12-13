import DoroIntegration.Symplectic
import TauCeti.GroupTheory.SpecificGroups.CFSG.BasicProperties.TypeB.Two
import CFSG.LocalAnalysis.ComponentClassification.CatalogueBSymplecticTwoTypePreservation
import CFSG.LocalAnalysis.ComponentClassification.UnbalancedCatalogSpExterior

/-!
# The rank-two symplectic entry

In odd characteristic every automorphism preserves the two parabolic types
and is semilinear. In characteristic two the exceptional automorphism has
square equal to Frobenius and generates the entire outer group.
-/

namespace Doro.Imported

open TauCeti CFSG.Assembly.LowTwoRank CFSG.RankThree.PartOne.OutStructure
open CFSG.ComponentClassification.CatalogueBSymplecticTwo
open CFSG.ComponentClassification.UnbalancedCatalog.SpChain
open CFSG.LocalAnalysis.ComponentInitial

theorem symplectic_two_outPNice (K : Type) [Field K] [Finite K] :
    OutPNice 3 (StatedProj (StatedSp 2 K)) := by
  by_cases h : ringChar K = 2
  · let _ : CharP K 2 := ringChar.of_eq h
    let _ : Fintype K := Fintype.ofFinite K
    obtain ⟨⟨f, hf⟩, _, hcard⟩ := FiniteField.card K 2
    have hc : Nat.card K = 2 ^ f := by rw [Nat.card_eq_fintype_card]; exact hcard
    obtain ⟨Fr, hFr, hord, hz, _, _⟩ :=
      finite_field_automorphism_fixed_field_cardinality Nat.prime_two hf hc
    obtain ⟨_, _, _, _, hcyc, _⟩ := exceptionalAut_structure hf hFr hord hz
    exact outPNice_of_isCyclic_outer (by decide) hcyc
  · apply symplectic_outPNice_of_semilinear K (by decide)
    exact (kernel_generation (K := K)).1.symm.trans (odd_symplectic_two_type_preservation h).2.1

theorem symplectic_typeB_two (q : PrimePower) (hv : (LieTypeIndex.B 2 q).Valid) :
    OutPNice 3 (ValidLieTypeIndex.Group ⟨.B 2 q,hv⟩) := by
  unfold ValidLieTypeIndex.Group
  rw [ValidLieTypeIndex.steinberg_B, GraphTwistedIndex.steinberg_B]
  let d := TypeB2LieIndex.of q hv
  let e := d.projectiveSymplecticEquivGroup.symm.trans (symplecticEquiv _ _)
  exact OutPNice.of_mulEquiv e (symplectic_two_outPNice _)

end Doro.Imported
