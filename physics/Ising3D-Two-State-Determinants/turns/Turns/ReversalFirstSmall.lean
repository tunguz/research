import Turns.ReversalFirstSmallEval

/-! # Exact kernel checks through degree twelve -/
namespace Turns.Reversal.Shared.Packing.Short
set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option Elab.async false

theorem shape8 : shapeOK 9 38 2 = true := by decide +kernel
theorem shape10 : shapeOK 11 47 3 = true := by decide +kernel
theorem shape12 : shapeOK 13 57 4 = true := by decide +kernel

theorem check8 : check 9 38 2 = true := by decide +kernel
theorem check10 : check 11 47 3 = true := by decide +kernel
theorem check12 : check 13 57 4 = true := by decide +kernel

end Turns.Reversal.Shared.Packing.Short
