import Turns.PressureGhostBox
import Turns.PressureShellSymmetry
import Turns.PressureResidues

/-!
# A two-cube test for the outstanding residue at degree 24

On the same finite shell compare the logarithmic derivative at half-degrees
12 and 4. The individual differences are divisible by three. Rotation groups
the noncubic boxes in triples, so their combined contribution vanishes
modulo nine. This leaves just the free cubes of side 4 and 5.
-/

namespace Turns.Pressure

open Ising3D Finset

/-- The two integer logarithmic derivative coefficients in a box. -/
def boxDifference (m : Fin 3 → ℕ) : ℤ :=
  boxLogScaled 12 (isoCount (m 0) (m 1) (m 2)) -
  boxLogScaled 4 (isoCount (m 0) (m 1) (m 2))

private theorem count_cyclic (x y z : ℕ) : isoCount y z x = isoCount x y z := by
  rw [← sortedCount_eq y z x, ← sortedCount_eq x y z]
  simp only [sortedCount]
  congr 1 <;> omega

theorem boxDifference_cyclic (m : Fin 3 → ℕ) :
    boxDifference (fun i ↦ m (i+1)) = boxDifference m := by
  exact congrArg (fun c ↦ boxLogScaled 12 c - boxLogScaled 4 c)
    (count_cyclic (m 0) (m 1) (m 2))

private theorem ghost_on_shell (k : ℕ) (hk : k ≤ 12) :
    ∑ m ∈ cubAG_shell 12, cubAG_beta 12 m *
      boxLogScaled k (isoCount (m 0) (m 1) (m 2)) = 6 * z (2*k) := by
  apply Int.cast_injective (α := ℚ)
  rw [Int.cast_sum, Int.cast_mul, z_cast, coeff, series, ← cubAB_F3_eq,
    cubAG_coeff_F3_shell 12 (by omega)]
  push_cast
  rw [Finset.mul_sum, Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hm : ![m 0, m 1, m 2] = m := by funext i; fin_cases i <;> rfl
  rw [boxLogScaled_eq k _ _ (isoCount_eq _ _ _), hm]
  ring

theorem boxDifference_total :
    ∑ m ∈ cubAG_shell 12, cubAG_beta 12 m * boxDifference m =
      6 * (z 24 - 125) := by
  simp only [boxDifference, mul_sub, Finset.sum_sub_distrib]
  rw [ghost_on_shell 12 le_rfl, ghost_on_shell 4 (by decide),
    z_table_le_twenty (2*4) (by decide)]
  rfl

/-- The remaining pressure congruence is equivalent to this one finite
comparison of the two cube logarithms. -/
theorem z24_iff_cubes :
    z 24 % 3 = 0 ↔ (boxDifference (fun _ ↦ 5) - boxDifference (fun _ ↦ 4)) % 9 = 6 := by
  have hd (m : Fin 3 → ℕ) : (3 : ℤ) ∣ boxDifference m :=
    box_ghost_three (m 0) (m 1) (m 2)
  have h := shell_non_cube boxDifference boxDifference_cyclic hd
  rw [boxDifference_total] at h
  omega

theorem exp_mod_three_of_cubes
    (h : (boxDifference (fun _ ↦ 5) - boxDifference (fun _ ↦ 4)) % 9 = 6)
    (n : ℕ) (hn : n ≤ 24) :
    PowerSeries.coeff n Euler.pressureUnit % 3 =
      if n = 0 ∨ n = 6 ∨ n = 12 then 1 else if n = 24 then 2 else 0 :=
  exp_mod_three_of_z24 (z24_iff_cubes.mpr h) n hn

end Turns.Pressure
