import Turns.PressurePackedLog
import Turns.PressureTransferTen

/-!
# Cubic pressure through twenty bonds

Six sorted boxes have at least twelve sites in a cross section. Each
calculation checks the required bit width and the integer transfer.
-/

namespace Turns.Pressure

-- Check the large tables sequentially to limit peak memory.
set_option Elab.async false

private theorem large443 : boxLogScaled 10 (isoCount 4 4 3) = -2158238770 := by
  rw [packed_log 4 4 3 10 36 (by decide +kernel)]
  decide +kernel

private theorem large444 : boxLogScaled 10 (isoCount 4 4 4) = -4333790064 := by
  rw [packed_log 4 4 4 10 41 (by decide +kernel)]
  decide +kernel

private theorem large543 : boxLogScaled 10 (isoCount 5 4 3) = -3078505719 := by
  rw [packed_log 5 4 3 10 39 (by decide +kernel)]
  decide +kernel

private theorem large544 : boxLogScaled 10 (isoCount 5 4 4) = -2906815938 := by
  rw [packed_log 5 4 4 10 44 (by decide +kernel)]
  decide +kernel

private theorem large553 : boxLogScaled 10 (isoCount 5 5 3) = -3069390424 := by
  rw [packed_log 5 5 3 10 43 (by decide +kernel)]
  decide +kernel

private theorem large643 : boxLogScaled 10 (isoCount 6 4 3) = -3363549518 := by
  rw [packed_log 6 4 3 10 42 (by decide +kernel)]
  decide +kernel

theorem coeff_twenty : coeff 20 = 5162283633 / 5 :=
  coeff_twenty_of_boxes large443 large444 large543 large544 large553 large643

end Turns.Pressure
