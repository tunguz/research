import Turns.PressurePackedLog

namespace Turns.Pressure

/-- A cross-section of twelve sites. The binomial coefficient bounds allow
31 bits per edge degree at order 16 and 33 bits at order 18. -/
theorem transfer_443 :
    boxLogScaled 8 (isoCount 4 4 3) = -6675742 ∧
    boxLogScaled 9 (isoCount 4 4 3) = -185177712 := by
  rw [packed_log 4 4 3 8 31 (by decide +kernel), packed_log 4 4 3 9 33 (by decide +kernel)]
  decide +kernel

end Turns.Pressure
