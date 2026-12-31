import Turns.ReversalFiniteQN8
import Turns.ReversalFiniteRefine

/-! # Kernel multiplication, q = -8, block B -/
noncomputable section
namespace Turns.Reversal.Conv.QN8
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false

theorem chunk1 : total (part (targetPieces 48 false :: rows) 1) = 0 := checked (E := (part (targetPieces 48 false :: rows) 1)) (by decide +kernel)

theorem chunk3 : total (part (targetPieces 48 false :: rows) 3) = 0 := checked (E := (part (targetPieces 48 false :: rows) 3)) (by decide +kernel)

theorem chunk5 : total (part (targetPieces 48 false :: rows) 5) = 0 := checked (E := (part (targetPieces 48 false :: rows) 5)) (by decide +kernel)

theorem chunk7 : total (part (targetPieces 48 false :: rows) 7) = 0 := checked (E := (part (targetPieces 48 false :: rows) 7)) (by decide +kernel)

theorem chunk9 : total (part (targetPieces 48 false :: rows) 9) = 0 := checked (E := (part (targetPieces 48 false :: rows) 9)) (by decide +kernel)

theorem chunk11 : total (part (targetPieces 48 false :: rows) 11) = 0 := checked (E := (part (targetPieces 48 false :: rows) 11)) (by decide +kernel)

private theorem chunk13_0 :
    check (part ((part (targetPieces 48 false :: rows) 13).map refineEq) 0) = true := by decide +kernel

private theorem chunk13_1 :
    check (part ((part (targetPieces 48 false :: rows) 13).map refineEq) 1) = true := by decide +kernel

private theorem chunk13_2 :
    check (part ((part (targetPieces 48 false :: rows) 13).map refineEq) 2) = true := by decide +kernel

theorem chunk13 : total (part (targetPieces 48 false :: rows) 13) = 0 := by
  apply refine_zero
  intro i
  fin_cases i
  · exact chunk13_0
  · exact chunk13_1
  · exact chunk13_2

private theorem chunk15_0 :
    check (part ((part (targetPieces 48 false :: rows) 15).map refineEq) 0) = true := by decide +kernel

private theorem chunk15_1 :
    check (part ((part (targetPieces 48 false :: rows) 15).map refineEq) 1) = true := by decide +kernel

private theorem chunk15_2 :
    check (part ((part (targetPieces 48 false :: rows) 15).map refineEq) 2) = true := by decide +kernel

theorem chunk15 : total (part (targetPieces 48 false :: rows) 15) = 0 := by
  apply refine_zero
  intro i
  fin_cases i
  · exact chunk15_0
  · exact chunk15_1
  · exact chunk15_2

end Turns.Reversal.Conv.QN8
