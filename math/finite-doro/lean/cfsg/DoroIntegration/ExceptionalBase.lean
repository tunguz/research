import DoroIntegration.OuterCriterion
import CFSG.LieType.Chevalley.OrdinaryEOuterOrder
import CFSG.LieType.Chevalley.G2ThreeAutomorphismNormalForm
import CFSG.LieType.Chevalley.OddF4G2AutomorphismNormalForm
import CFSG.LocalAnalysis.ComponentClassification.UnbalancedCatalogG2EvenAutomorphisms

/-!
# Commutators of exceptional automorphisms

For E₇ and E₈ the diagonal kernel has order dividing two and one respectively.
For G₂, and for F₄ in odd characteristic, the entire outer group embeds
in a cyclic group. In characteristic three the target for G₂ uses the
exceptional automorphism whose square is Frobenius.
-/

namespace Doro.Imported

open CFSG.LieType.Ree CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley
open CFSG.LocalAnalysis.ComponentInitial CFSG.ComponentClassification.UnbalancedCatalog
open CFSG.RankThree.PartOne.OutStructure
open scoped commutatorElement

variable {B C : Type} [Group B] [Group C]

theorem entry_of_aut_kernel {A : Type*} [Group A] (e : B ≃* C) (φ : MulAut C →* A)
    (ab : ∀ a b : A, a * b = b * a)
    (hk : φ.ker = (MulAut.conj : C →* MulAut C).range) : Entry B := by
  apply entry_of_inner_commutators e
  intro a b
  rw [← hk, MonoidHom.mem_ker, map_commutatorElement]
  exact commutatorElement_eq_one_iff_mul_comm.mpr (ab _ _)

variable {K : Type} [Field K] [Finite K]

theorem entry_E78 {τ : Tag} (hτ : τ = .E7 ∨ τ = .E8) (e : B ≃* adjointGroup τ K) :
    Entry B := by
  obtain ⟨φ,_,_,hd⟩ := exists_outer_hom_E (K := K) (Or.inr hτ)
  apply entry_of_outer_map e φ (ringAut_prod_comm K _)
  intro h
  have h3 := dvd_trans h hd
  rcases hτ with rfl | rfl
  · rw [det_cartan_E7] at h3
    exact (by decide : ¬ (3 : ℕ) ∣ (2 : ℤ).natAbs) h3
  · rw [det_cartan_E8] at h3
    exact (by decide : ¬ (3 : ℕ) ∣ (1 : ℤ).natAbs) h3

theorem entry_odd_F4_G2 {τ : Tag} {p f : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hf : 1 ≤ f) (hK : Nat.card K = p ^ f)
    (hτ : τ = .F4 ∨ (τ = .G2 ∧ p ≠ 3)) (e : B ≃* adjointGroup τ K) : Entry B := by
  obtain ⟨_,φ,_,_,hk,_⟩ :=
    odd_F4_and_nonexceptional_G2_automorphism_normal_form hp hp2 hf K hK τ hτ
  exact entry_of_aut_kernel e φ (ringAut_comm K) hk

theorem entry_G2 {p f : ℕ} (hp : p.Prime) (hf : 1 ≤ f) (hK : Nat.card K = p ^ f)
    (hsize : 3 ≤ p ^ f) (e : B ≃* adjointGroup .G2 K) : Entry B := by
  by_cases hp2 : p = 2
  · subst p
    have hf2 : 2 ≤ f := by
      by_contra h
      have h1 : f = 1 := by omega
      rw [h1, pow_one] at hsize
      omega
    obtain ⟨_,φ,_,_,hk,_⟩ := even_G2_exact_automorphism_normal_form hf2 K hK
    exact entry_of_aut_kernel e φ (ringAut_comm K) hk
  by_cases hp3 : p = 3
  · subst p
    let _ : CharP K 3 := finite_field_prime_power_characteristic Nat.prime_three hf hK
    let _ : CharP K ReeTag.G2.prime := (inferInstance : CharP K 3)
    obtain ⟨_,_,⟨φ,_,_,hk⟩,_⟩ := G2_three_exact_automorphism_normal_form hf K hK
    exact entry_of_aut_kernel e φ (fun a b => mul_comm a b) hk
  exact entry_odd_F4_G2 hp hp2 hf hK (.inr ⟨rfl,hp3⟩) e

end Doro.Imported
