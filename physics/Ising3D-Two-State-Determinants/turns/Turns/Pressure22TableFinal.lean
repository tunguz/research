import Turns.Pressure22Model
import Turns.Pressure22Table
import Turns.Pressure22TableLog

/-!
# Residues of the largest three boxes

The three computations below take the scaled logarithmic coefficient
directly from the reduced ternary lanes. We compare the ternary transfer
with the full even-subgraph counts separately.
-/

namespace Turns.Pressure.Ternary

set_option Elab.async false

theorem packed544 : boxLogScaled 11 (read (result 5 4 4)) % 3 = 1 := by decide +kernel

theorem packed644 : boxLogScaled 11 (read (result 6 4 4)) % 3 = 0 := by decide +kernel

theorem packed554 : boxLogScaled 11 (read (result 5 5 4)) % 3 = 1 := by decide +kernel

end Turns.Pressure.Ternary
