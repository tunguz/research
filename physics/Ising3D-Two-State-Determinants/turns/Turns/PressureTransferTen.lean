import Turns.PressureTransfer
import Turns.PressureTransferTable
import Turns.PressureTransferSmall

/-!
# The shell of order 20

After sorting the sides, precisely six boxes have cross-section at least
twelve. Their values are supplied separately to allow packed transfers.
The kernel checks the remaining entries with the isotropic recurrence.
-/

namespace Turns.Pressure

private def tableTen : ℕ → ℕ → ℕ → ℤ
  | 4, 4, 3 => -2158238770
  | 4, 4, 4 => -4333790064
  | 5, 4, 3 => -3078505719
  | 5, 4, 4 => -2906815938
  | 5, 5, 3 => -3069390424
  | 6, 4, 3 => -3363549518
  | x, y, z => smallLog 10 x y z

private theorem sum_tableTen : tableSum 10 tableTen = 10324567266 := by
  decide +kernel

/-- The six largest box evaluations determine the remaining contribution to
`f₂₀`. Each supplied number is the scaled logarithmic coefficient of a finite
free box, computed in the variable `t²`. -/
theorem coeff_twenty_of_boxes
    (h443 : boxLogScaled 10 (isoCount 4 4 3) = -2158238770)
    (h444 : boxLogScaled 10 (isoCount 4 4 4) = -4333790064)
    (h543 : boxLogScaled 10 (isoCount 5 4 3) = -3078505719)
    (h544 : boxLogScaled 10 (isoCount 5 4 4) = -2906815938)
    (h553 : boxLogScaled 10 (isoCount 5 5 3) = -3069390424)
    (h643 : boxLogScaled 10 (isoCount 6 4 3) = -3363549518) :
    coeff 20 = 5162283633 / 5 := by
  have ht (x y z : ℕ) : tableTen x y z = boxLogScaled 10 (isoCount x y z) := by
    unfold tableTen
    split
    · exact h443.symm
    · exact h444.symm
    · exact h543.symm
    · exact h544.symm
    · exact h553.symm
    · exact h643.symm
    · exact smallLog_eq _ _ _ _
  have h := coeff_transfer 10 (by decide)
  rw [transfer_table 10 tableTen ht, sum_tableTen] at h
  norm_num at h
  linarith

end Turns.Pressure
