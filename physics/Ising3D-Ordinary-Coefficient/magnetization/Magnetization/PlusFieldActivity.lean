import Magnetization.PlusFieldTranslation
import Magnetization.PlusFieldWeight
import Magnetization.PlusFieldEuler

/-!
# The finite activity derivative as a spin observable

In the plus-boundary model, each minus spin is marked once by Euler
differentiation. After cancellation of the all-plus weight, this gives
the expected fraction of minus spins in every finite region.
-/

namespace Magnetization

open Ising3D Certificate

private theorem plusSpatialMean_eq_density (K h : ℝ) {A : Finset Site} (hA : A.Nonempty) :
    plusSpatialMean K h A = 1 - 2 *
      (siteField_gibbs A (siteField_latticeCoupling K) (adcsPlusField K A + fun _ => h)
        (fun S => (S.card : ℝ)) / A.card) := by
  let J := siteField_latticeCoupling K
  let g := adcsPlusField K A + fun _ => h
  have hsum : ∑ x ∈ A, siteField_sum A J g (fun S => spin S x) =
      (A.card : ℝ) * siteField_partition A J g -
        2 * siteField_sum A J g (fun S => (S.card : ℝ)) := by
    simp only [siteField_sum, siteField_partition]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_comm]
    refine Finset.sum_congr rfl fun S hS => ?_
    have hs := plusField_spin_sum 1 (Finset.mem_powerset.mp hS)
    simp only [one_mul, mul_one] at hs
    rw [← Finset.sum_mul, hs]
    ring
  have hZ := (siteField_partition_pos A J g).ne'
  have hn : (A.card : ℝ) ≠ 0 := by exact_mod_cast hA.card_pos.ne'
  change (∑ x ∈ A, siteField_sum A J g (fun S => spin S x) / siteField_partition A J g)
    / (A.card : ℝ) = 1 - 2 *
    (siteField_sum A J g (fun S => (S.card : ℝ)) / siteField_partition A J g / A.card)
  rw [← Finset.sum_div, hsum]
  field_simp

/-- The normalized Euler derivative is the expected fraction of minus spins. -/
theorem eulerMean_eq_minus_density (K h : ℝ) (A : Finset Site) :
    eulerMean A (Real.exp (-4 * K)) (Real.exp (-2 * h)) =
      ((siteField_gibbs A (siteField_latticeCoupling K) (adcsPlusField K A + fun _ => h)
        (fun S => (S.card : ℝ)) / A.card : ℝ) : ℂ) := by
  let w := siteField_weight A (siteField_latticeCoupling K) (adcsPlusField K A + fun _ => h)
  have hw : (w ∅ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (siteField_weight_pos _ _ _ _).ne'
  have hweight (S : Finset Site) (hS : S ∈ A.powerset) :
      (w S : ℂ) = w ∅ * ((Real.exp (-2 * h) : ℂ) ^ S.card *
        (Real.exp (-4 * K) : ℂ) ^ isoFld_half S) := by
    unfold w
    rw [plusField_weight K h (Finset.mem_powerset.mp hS), mul_assoc]
    push_cast
    rfl
  rw [eulerMean, ← mul_div_assoc, plus_activity_derivative, plus_activity_eval,
    siteField_gibbs, siteField_sum, siteField_partition]
  simp only [Complex.ofReal_sum, Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_mul]
  congr 1
  rw [← mul_div_mul_left _ _ hw, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun S hS => ?_
    rw [mul_left_comm, ← hweight S hS]
  · exact Finset.sum_congr rfl fun S hS => (hweight S hS).symm

/-- The polynomial and spin definitions agree exactly, with exterior
bonds included in the site fields. -/
theorem plusSpatialMean_eq_eulerMean (K h : ℝ) {A : Finset Site} (hA : A.Nonempty) :
    (plusSpatialMean K h A : ℂ) =
      1 - 2 * eulerMean A (Real.exp (-4 * K)) (Real.exp (-2 * h)) := by
  rw [plusSpatialMean_eq_density K h hA, eulerMean_eq_minus_density]
  push_cast
  rfl

end Magnetization
