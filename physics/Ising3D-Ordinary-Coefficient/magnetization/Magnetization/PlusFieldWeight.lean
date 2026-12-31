import Ising.Shared.Criticality.WalkBounds.Isotropic
import Ising.Shared.LowTemperature.Expansion.NormBonds
import Ising.Shared.MagneticField.Isotropic.Definitions

/-! # Plus-boundary spin weights in activity variables

For any finite region, a minus spin costs a factor `exp (-2 * h)`.
Every disagreeing bond costs `exp (-2 * K)`, including bonds to the
frozen exterior. Grouping these bonds in pairs gives `isoFld_half S`.
-/

open Ising3D Finset

namespace Magnetization

/-- The field term for minus set `S`, including the constant all-plus contribution. -/
theorem plusField_spin_sum (h : ℝ) {A S : Finset Site} (hS : S ⊆ A) :
    ∑ x ∈ A, h * spin S x = h * A.card - 2 * h * S.card := by
  have hs (x : Site) :
      h * spin S x = h - 2 * h * (if x ∈ S then 1 else 0) := by
    unfold spin
    split <;> ring
  simp only [hs]
  rw [sum_sub_distrib, sum_const, ← mul_sum, sum_boole, filter_mem_eq_inter,
    inter_eq_right.mpr hS, nsmul_eq_mul, mul_comm (A.card : ℝ)]

private theorem plusField_bond_energy (K : ℝ) {A S : Finset Site} (hS : S ⊆ A) :
    siteField_energy A (siteField_latticeCoupling K) (adcsPlusField K A) S =
      (∑ i : Fin 3, K * ((A ∪ A.image (· - unitVec i)).card : ℝ)) -
        4 * K * isoFld_half S := by
  have hdir (i : Fin 3) :
      ∑ b ∈ (quickEvalHt_plusBonds A).filter (fun b ↦ b.2 = i),
        K * (spin S b.1 * spin S (b.1 + unitVec b.2)) =
      K * ((A ∪ A.image (· - unitVec i)).card : ℝ) - 2 * K * (lowT_bdry i S).card := by
    rw [lowTM_plusBonds_filter, sum_image fun v _ w _ h ↦ (Prod.mk.inj h).1]
    simp only [lowTM_spin_mul_spin]
    exact plusField_spin_sum K (lowTM_bdry_subset_dirEnds hS i)
  have hcount : ((lowT_bdry 0 S).card : ℝ) + (lowT_bdry 1 S).card + (lowT_bdry 2 S).card =
      2 * isoFld_half S := by
    unfold isoFld_half
    exact_mod_cast (Nat.two_mul_div_two_of_even
      (((lowT_bdry_card_even 0 S).add (lowT_bdry_card_even 1 S)).add
        (lowT_bdry_card_even 2 S))).symm
  rw [← quickEvalHt_energy_iso A K (mem_powerset.mpr hS), quickEvalHt_energy,
    ← sum_fiberwise _ Prod.snd]
  simp only [hdir, sum_sub_distrib, ← mul_sum]
  rw [Fin.sum_univ_three (fun i ↦ ((lowT_bdry i S).card : ℝ)), hcount]
  ring

/-- Exact weight relative to the all-plus configuration, with the full lattice boundary. -/
theorem plusField_weight (K h : ℝ) {A S : Finset Site} (hS : S ⊆ A) :
    siteField_weight A (siteField_latticeCoupling K) (adcsPlusField K A + fun _ ↦ h) S =
      siteField_weight A (siteField_latticeCoupling K) (adcsPlusField K A + fun _ ↦ h) ∅ *
        (Real.exp (-2 * h)) ^ S.card * (Real.exp (-4 * K)) ^ isoFld_half S := by
  have h0 : isoFld_half ∅ = 0 := by simp [isoFld_half, lowT_bdry]
  rw [siteField_weight_add, siteField_weight_add A _ _ _ ∅, siteField_weight, siteField_weight,
    plusField_spin_sum h hS, plusField_spin_sum h (empty_subset A),
    plusField_bond_energy K hS, plusField_bond_energy K (empty_subset A),
    h0, card_empty, Nat.cast_zero, ← Real.exp_natCast_mul, ← Real.exp_natCast_mul]
  simp only [← Real.exp_add]
  congr 1
  ring

end Magnetization
