import Turns.ReversalFirstSixteen

/-! # Kernel check of the shared normal form at order 18

The weighted transition bound permits a 57-bit stride in this row.
The first computation checks the stride and all table exponents.
The second compares the packed walk and the packed table.
-/
namespace Turns.Reversal.Shared.Packing.Tight
set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option Elab.async false

theorem shape18 : shapeOK9 19 57 7 = true := by decide +kernel

theorem check18 : Short.check 19 57 7 = true := by decide +kernel

end Turns.Reversal.Shared.Packing.Tight
