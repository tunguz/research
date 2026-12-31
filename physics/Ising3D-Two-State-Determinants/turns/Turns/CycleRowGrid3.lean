import Turns.CycleRowGrid

/-! # Cyclic order 14, interpolation batch 4 of four -/

namespace Turns.CycleRow.Fast

set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false

theorem node_3_0 : grid 3 0 = true := by decide +kernel
theorem node_7_0 : grid 7 0 = true := by decide +kernel
theorem node_3_1 : grid 3 1 = true := by decide +kernel
theorem node_0_2 : grid 0 2 = true := by decide +kernel
theorem node_4_2 : grid 4 2 = true := by decide +kernel
theorem node_1_3 : grid 1 3 = true := by decide +kernel
theorem node_5_3 : grid 5 3 = true := by decide +kernel
theorem node_3_4 : grid 3 4 = true := by decide +kernel
theorem node_1_5 : grid 1 5 = true := by decide +kernel
theorem node_0_6 : grid 0 6 = true := by decide +kernel
theorem node_4_6 : grid 4 6 = true := by decide +kernel
theorem node_3_7 : grid 3 7 = true := by decide +kernel
theorem node_3_8 : grid 3 8 = true := by decide +kernel
theorem node_0_10 : grid 0 10 = true := by decide +kernel
theorem node_1_11 : grid 1 11 = true := by decide +kernel
theorem node_0_14 : grid 0 14 = true := by decide +kernel

end Turns.CycleRow.Fast
