import Turns.PressureTransferTable
import Turns.PressureTransferSmall

namespace Turns.Pressure

/-- The shell through degree 14 uses cross-sections of at most nine sites. -/
theorem transfer_seven : transfer 7 = 2234190 := by
  rw [transfer_table 7 (smallLog 7) (smallLog_eq 7)]
  decide +kernel

end Turns.Pressure
