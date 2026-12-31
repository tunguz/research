import Turns.CycleRowGrid

/-! # Cyclic order 14, interpolation batch 2 of four -/

namespace Turns.CycleRow.Fast

set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false

theorem node_1_0 : grid 1 0 = true := by decide +kernel
theorem node_5_0 : grid 5 0 = true := by decide +kernel
theorem node_1_1 : grid 1 1 = true := by decide +kernel
theorem node_5_1 : grid 5 1 = true := by decide +kernel
theorem node_2_2 : grid 2 2 = true := by decide +kernel
theorem node_6_2 : grid 6 2 = true := by decide +kernel
theorem node_3_3 : grid 3 3 = true := by decide +kernel
theorem node_1_4 : grid 1 4 = true := by decide +kernel
theorem node_5_4 : grid 5 4 = true := by decide +kernel
theorem node_3_5 : grid 3 5 = true := by decide +kernel
theorem node_2_6 : grid 2 6 = true := by decide +kernel
theorem node_1_7 : grid 1 7 = true := by decide +kernel
theorem node_1_8 : grid 1 8 = true := by decide +kernel
theorem node_1_9 : grid 1 9 = true := by decide +kernel
theorem node_2_10 : grid 2 10 = true := by decide +kernel
theorem node_1_12 : grid 1 12 = true := by decide +kernel

end Turns.CycleRow.Fast
