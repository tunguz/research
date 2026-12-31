import Turns.CycleRowGrid

/-! # Cyclic order 14, interpolation batch 1 of four -/

namespace Turns.CycleRow.Fast

set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false

theorem node_0_0 : grid 0 0 = true := by decide +kernel
theorem node_4_0 : grid 4 0 = true := by decide +kernel
theorem node_0_1 : grid 0 1 = true := by decide +kernel
theorem node_4_1 : grid 4 1 = true := by decide +kernel
theorem node_1_2 : grid 1 2 = true := by decide +kernel
theorem node_5_2 : grid 5 2 = true := by decide +kernel
theorem node_2_3 : grid 2 3 = true := by decide +kernel
theorem node_0_4 : grid 0 4 = true := by decide +kernel
theorem node_4_4 : grid 4 4 = true := by decide +kernel
theorem node_2_5 : grid 2 5 = true := by decide +kernel
theorem node_1_6 : grid 1 6 = true := by decide +kernel
theorem node_0_7 : grid 0 7 = true := by decide +kernel
theorem node_0_8 : grid 0 8 = true := by decide +kernel
theorem node_0_9 : grid 0 9 = true := by decide +kernel
theorem node_1_10 : grid 1 10 = true := by decide +kernel
theorem node_0_12 : grid 0 12 = true := by decide +kernel

end Turns.CycleRow.Fast
