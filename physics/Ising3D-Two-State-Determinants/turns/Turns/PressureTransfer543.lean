import Turns.PressurePackedLog

namespace Turns.Pressure

/-- Largest noncubic box needed through degree 18. -/
theorem transfer_543 : boxLogScaled 9 (isoCount 5 4 3) = -169902270 := by
  rw [packed_log 5 4 3 9 37 (by decide +kernel)]
  decide +kernel

end Turns.Pressure
