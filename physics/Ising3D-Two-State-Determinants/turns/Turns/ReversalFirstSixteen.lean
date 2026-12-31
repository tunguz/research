import Turns.ReversalFirstTight

/-! # Kernel check of the shared normal form at order 16

The weighted transition bound permits a 50-bit stride in this row.
The first computation checks the stride and all table exponents.
The second compares the packed walk and the packed table.
-/
namespace Turns.Reversal.Shared.Packing.Tight
set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option Elab.async false

theorem shape16 : shapeOK9 17 50 6 = true := by decide +kernel

theorem check16 : Short.check 17 50 6 = true := by decide +kernel

end Turns.Reversal.Shared.Packing.Tight
