import Turns.PressurePackedLog
import Turns.PressureTransferNine

/-!
# Cubic pressure through eighteen bonds

The largest cross section is 4 × 4. An even graph contributes only at an
even degree, so the coefficient count can use two adjacent base-`2^38` digits.
-/

namespace Turns.Pressure

theorem boxLogScaled444 : boxLogScaled 9 (isoCount 4 4 4) = -108197856 := by
  rw [packed_log 4 4 4 9 38 (by decide +kernel)]
  decide +kernel

theorem coeff_eighteen : coeff 18 = 201010408 / 3 :=
  coeff_eighteen_of_cube boxLogScaled444

end Turns.Pressure
