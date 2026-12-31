import Turns.CycleRowGrid

/-! # Cyclic order 14, interpolation batch 3 of four -/

namespace Turns.CycleRow.Fast

set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false

theorem node_2_0 : grid 2 0 = true := by decide +kernel
theorem node_6_0 : grid 6 0 = true := by decide +kernel
theorem node_2_1 : grid 2 1 = true := by decide +kernel
theorem node_6_1 : grid 6 1 = true := by decide +kernel
theorem node_3_2 : grid 3 2 = true := by decide +kernel
theorem node_0_3 : grid 0 3 = true := by decide +kernel
theorem node_4_3 : grid 4 3 = true := by decide +kernel
theorem node_2_4 : grid 2 4 = true := by decide +kernel
theorem node_0_5 : grid 0 5 = true := by decide +kernel
theorem node_4_5 : grid 4 5 = true := by decide +kernel
theorem node_3_6 : grid 3 6 = true := by decide +kernel
theorem node_2_7 : grid 2 7 = true := by decide +kernel
theorem node_2_8 : grid 2 8 = true := by decide +kernel
theorem node_2_9 : grid 2 9 = true := by decide +kernel
theorem node_0_11 : grid 0 11 = true := by decide +kernel
theorem node_0_13 : grid 0 13 = true := by decide +kernel

end Turns.CycleRow.Fast
