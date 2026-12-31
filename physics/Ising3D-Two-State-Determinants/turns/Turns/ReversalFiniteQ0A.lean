import Turns.ReversalFiniteQ0
import Turns.ReversalFiniteTarget

/-! # Kernel multiplication, q = 0, block A -/
noncomputable section
namespace Turns.Reversal.Conv.Q0
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false

theorem chunk0 : check (part (targetPieces 8 true :: rows) 0) = true := by decide +kernel
theorem chunk1 : check (part (targetPieces 8 true :: rows) 1) = true := by decide +kernel
theorem chunk2 : check (part (targetPieces 8 true :: rows) 2) = true := by decide +kernel
theorem chunk3 : check (part (targetPieces 8 true :: rows) 3) = true := by decide +kernel
theorem chunk4 : check (part (targetPieces 8 true :: rows) 4) = true := by decide +kernel
theorem chunk5 : check (part (targetPieces 8 true :: rows) 5) = true := by decide +kernel
theorem chunk6 : check (part (targetPieces 8 true :: rows) 6) = true := by decide +kernel
theorem chunk7 : check (part (targetPieces 8 true :: rows) 7) = true := by decide +kernel
end Turns.Reversal.Conv.Q0
