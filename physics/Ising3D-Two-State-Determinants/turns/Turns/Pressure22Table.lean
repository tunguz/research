import Turns.Pressure22TableSmall

/-!
# The three largest boxes for order 22

The degree-22 normalized logarithmic derivative is one sixth of the
signed shell sum. Computing the latter modulo nine therefore suffices.
Permutations of each of the remaining three shapes give a multiple of
three, so each of these shapes is needed only modulo three.
-/

namespace Turns.Pressure
open Ising3D

private theorem factor_ite (r a b : ℤ) (P : Prop) [Decidable P] :
    (if P then a * (r * b) else 0) = r * (if P then a*b else 0) := by
  split <;> ring

theorem tableSum_add_mul (n : ℕ) (f g : ℕ → ℕ → ℕ → ℤ) (r : ℤ) :
    tableSum n (fun i j k => f i j k + r * g i j k) =
      tableSum n f + r * tableSum n g := by
  simp only [tableSum, shellSum, list_sum_flatMap_range_three, mul_add, ite_add_zero,
    factor_ite, Finset.sum_add_distrib, ← Finset.mul_sum]

private def indicator (a b c i j k : ℕ) : ℤ :=
  if i = a ∧ j = b ∧ k = c then 1 else 0

private theorem weight544 : tableSum 11 (indicator 5 4 4) = -15 := by decide +kernel
private theorem weight554 : tableSum 11 (indicator 5 5 4) = 3 := by decide +kernel
private theorem weight644 : tableSum 11 (indicator 6 4 4) = 3 := by decide +kernel

private def largeEleven (i j k : ℕ) : ℤ := boxLogScaled 11 (isoCount i j k)

private theorem splitEleven (i j k : ℕ) :
    smallEleven i j k + largeEleven 5 4 4 * indicator 5 4 4 i j k +
      largeEleven 5 5 4 * indicator 5 5 4 i j k +
      largeEleven 6 4 4 * indicator 6 4 4 i j k =
      boxLogScaled 11 (isoCount i j k) := by
  unfold smallEleven
  split
  all_goals simp only [indicator, largeEleven, eleven443, eleven444, eleven543, eleven553,
    eleven643, eleven653, eleven662, eleven743]
  all_goals norm_num
  rw [smallLog_eq]
  have h544 : ¬ (i = 5 ∧ j = 4 ∧ k = 4) := by grind
  have h554 : ¬ (i = 5 ∧ j = 5 ∧ k = 4) := by grind
  have h644 : ¬ (i = 6 ∧ j = 4 ∧ k = 4) := by grind
  simp only [h544, h554, h644, ↓reduceIte, add_zero]

theorem transfer_eleven : transfer 11 =
    -681616332606 + boxLogScaled 11 (isoCount 5 4 4) * (-15) +
      boxLogScaled 11 (isoCount 5 5 4) * 3 + boxLogScaled 11 (isoCount 6 4 4) * 3 := by
  rw [transfer_table 11 _ splitEleven, tableSum_add_mul, tableSum_add_mul,
    tableSum_add_mul, weight544, weight554, weight644, smallEleven_sum]
  rfl

private theorem shell_mod_three {z a b c : ℤ}
    (ht : 6 * z = -681616332606 + a * (-15) + b * 3 + c * 3)
    (ha : a % 3 = 1) (hb : b % 3 = 1) (hc : c % 3 = 0) : z % 3 = 2 := by
  omega

theorem z_twenty_two_of_boxes
    (h544 : boxLogScaled 11 (isoCount 5 4 4) % 3 = 1)
    (h554 : boxLogScaled 11 (isoCount 5 5 4) % 3 = 1)
    (h644 : boxLogScaled 11 (isoCount 6 4 4) % 3 = 0) :
    z 22 % 3 = 2 := by
  have ht : 6 * z 22 = transfer 11 := by
    apply Int.cast_injective (α := ℚ)
    rw [Int.cast_mul, z_cast, ← coeff_transfer 11 (by decide)]
    norm_num
    ring
  rw [transfer_eleven] at ht
  exact shell_mod_three ht h544 h554 h644

end Turns.Pressure
