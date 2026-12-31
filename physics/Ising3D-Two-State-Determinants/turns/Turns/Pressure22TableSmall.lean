import Turns.PressureTransfer
import Turns.PressureTransferTable
import Turns.PressureTransferSmall

/-!
# The degree-22 pressure shell

After sorting the sides, only three noncubic boxes remain to be computed
modulo three. The sorted shell weights of those boxes are multiples of three.
All other entries of the shell are checked over the integers.
-/

namespace Turns.Pressure

-- Run the large packed reductions sequentially.
set_option Elab.async false

theorem eleven443 : boxLogScaled 11 (isoCount 4 4 3) = -16662974416 := by
  rw [packed_log 4 4 3 11 38 (by decide +kernel)]
  decide +kernel

theorem eleven444 : boxLogScaled 11 (isoCount 4 4 4) = -62307488496 := by
  rw [packed_log 4 4 4 11 43 (by decide +kernel)]
  decide +kernel

theorem eleven543 : boxLogScaled 11 (isoCount 5 4 3) = -34481183066 := by
  rw [packed_log 5 4 3 11 42 (by decide +kernel)]
  decide +kernel

theorem eleven553 : boxLogScaled 11 (isoCount 5 5 3) = -53396805000 := by
  rw [packed_log 5 5 3 11 46 (by decide +kernel)]
  decide +kernel

theorem eleven643 : boxLogScaled 11 (isoCount 6 4 3) = -45153222686 := by
  rw [packed_log 6 4 3 11 45 (by decide +kernel)]
  decide +kernel

theorem eleven653 : boxLogScaled 11 (isoCount 6 5 3) = -55694529671 := by
  rw [packed_log 6 5 3 11 49 (by decide +kernel)]
  decide +kernel

theorem eleven662 : boxLogScaled 11 (isoCount 6 6 2) = -7342549984 := by
  rw [packed_log 6 6 2 11 45 (by decide +kernel)]
  decide +kernel

theorem eleven743 : boxLogScaled 11 (isoCount 7 4 3) = -53030866537 := by
  rw [packed_log 7 4 3 11 48 (by decide +kernel)]
  decide +kernel

def smallEleven : ℕ → ℕ → ℕ → ℤ
  | 4, 4, 3 => -16662974416
  | 4, 4, 4 => -62307488496
  | 5, 4, 3 => -34481183066
  | 5, 4, 4 => 0
  | 5, 5, 3 => -53396805000
  | 5, 5, 4 => 0
  | 6, 4, 3 => -45153222686
  | 6, 4, 4 => 0
  | 6, 5, 3 => -55694529671
  | 6, 6, 2 => -7342549984
  | 7, 4, 3 => -53030866537
  | x, y, z => smallLog 11 x y z

theorem smallEleven_sum : tableSum 11 smallEleven = -681616332606 := by
  decide +kernel

end Turns.Pressure
