import Turns.ReversalFiniteQ0A

/-! # Combined multiplication check, q = 0 -/
noncomputable section
namespace Turns.Reversal.Conv.Q0
set_option maxHeartbeats 10000000

theorem complete (s : Fin 8) : check (part (targetPieces 8 true :: rows) s) = true := by
  fin_cases s
  · exact chunk0
  · exact chunk1
  · exact chunk2
  · exact chunk3
  · exact chunk4
  · exact chunk5
  · exact chunk6
  · exact chunk7
end Turns.Reversal.Conv.Q0
