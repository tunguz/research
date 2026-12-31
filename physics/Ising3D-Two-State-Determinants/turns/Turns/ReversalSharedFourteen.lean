import Turns.ReversalFirstSmallEval

/-! # Independent integer computation of the order-fourteen row

The signed shifts have a stride of 66 bits. The first check validates
that bound and the monomial indices, the second checks the rooted walk.
-/
namespace Turns.Reversal.Shared.Packing.Short
set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option Elab.async false

theorem shape_fourteen : shapeOK 15 66 5 = true := by decide +kernel

theorem check_fourteen : check 15 66 5 = true := by decide +kernel

end Turns.Reversal.Shared.Packing.Short
