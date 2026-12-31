import Turns.PressureTransferTable
import Turns.PressureTransferSmall
import Turns.PressureTransfer443
import Turns.PressureTransfer543
import Turns.PressureTransfer

/-! # Order 18 from the noncubic transfers and the remaining cube -/

namespace Turns.Pressure

/-- Separate the large cross-sections so the kernel can release their working
storage before the next box. -/
private def tableNine : ℕ → ℕ → ℕ → ℤ
  | 4, 4, 4 => -108197856
  | 5, 4, 3 => -169902270
  | 4, 4, 3 => -185177712
  | x, y, z => smallLog 9 x y z

private theorem tableNine_eq (h444 : boxLogScaled 9 (isoCount 4 4 4) = -108197856) (x y z : ℕ) :
    tableNine x y z = boxLogScaled 9 (isoCount x y z) := by
  unfold tableNine
  split
  · exact h444.symm
  · exact transfer_543.symm
  · exact transfer_443.2.symm
  · exact smallLog_eq _ _ _ _

theorem transfer_nine_of_cube (h444 : boxLogScaled 9 (isoCount 4 4 4) = -108197856) :
    transfer 9 = 603031224 := by
  rw [transfer_table 9 tableNine (tableNine_eq h444)]
  decide +kernel

theorem coeff_eighteen_of_cube (h444 : boxLogScaled 9 (isoCount 4 4 4) = -108197856) :
    coeff 18 = 201010408 / 3 := by
  have h := coeff_transfer 9 (by decide)
  rw [transfer_nine_of_cube h444] at h
  norm_num at h
  linarith

end Turns.Pressure
