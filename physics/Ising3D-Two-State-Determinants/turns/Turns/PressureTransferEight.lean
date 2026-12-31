import Turns.PressureTransferTable
import Turns.PressureTransferSmall
import Turns.PressureTransfer443

namespace Turns.Pressure

/-- Reuse the largest evaluation across permutations of the box sides. -/
private def tableEight : ℕ → ℕ → ℕ → ℤ
  | 4, 4, 3 => -6675742
  | x, y, z => smallLog 8 x y z

private theorem tableEight_eq (x y z : ℕ) :
    tableEight x y z = boxLogScaled 8 (isoCount x y z) := by
  unfold tableEight
  split
  · exact transfer_443.1.symm
  · exact smallLog_eq _ _ _ _

/-- The exact scaled coefficient of the degree-16 shell. -/
theorem transfer_eight : transfer 8 = 36118062 := by
  rw [transfer_table 8 tableEight tableEight_eq]
  decide +kernel

end Turns.Pressure
