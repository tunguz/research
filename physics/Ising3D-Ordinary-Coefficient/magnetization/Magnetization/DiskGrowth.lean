import Ising.Shared.Foundations.Prelude

namespace Magnetization

/-- The complex growth exponent associated with a temperature in §4. -/
noncomputable def diskGrowth (Y : ℂ) : ℝ :=
  2 * Real.arcosh (Real.sqrt (‖1 - Y‖ / (1 - ‖Y‖)))

end Magnetization
