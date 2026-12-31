import Turns.ReversalRepeatFinTransSplit
import Turns.ReversalRepeatFinTransChunksData

/-! # Comparison of both shared rows with each chart -/
namespace Turns.Reversal.Poles.Secondary.Trans

set_option maxRecDepth 500000
set_option maxHeartbeats 0
set_option Elab.async false

theorem agreeTail (q : ℤ) (hq : q = 0 ∨ q = 1 ∨ q = -1) :
    tailChecks merged q ((orders q).drop (count q)) ((rows q).drop (count q)) = true := by
  rcases hq with rfl | rfl | rfl <;> decide +kernel

end Turns.Reversal.Poles.Secondary.Trans
