import Turns.ReversalFiniteQN8
import Turns.ReversalFiniteRefine

/-! # Kernel multiplication, q = -8, block D -/
noncomputable section
namespace Turns.Reversal.Conv.QN8
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false

theorem chunk17 : total (part (targetPieces 48 false :: rows) 17) = 0 := checked (E := (part (targetPieces 48 false :: rows) 17)) (by decide +kernel)

theorem chunk19 : total (part (targetPieces 48 false :: rows) 19) = 0 := checked (E := (part (targetPieces 48 false :: rows) 19)) (by decide +kernel)

theorem chunk21 : total (part (targetPieces 48 false :: rows) 21) = 0 := checked (E := (part (targetPieces 48 false :: rows) 21)) (by decide +kernel)

theorem chunk23 : total (part (targetPieces 48 false :: rows) 23) = 0 := checked (E := (part (targetPieces 48 false :: rows) 23)) (by decide +kernel)

theorem chunk25 : total (part (targetPieces 48 false :: rows) 25) = 0 := checked (E := (part (targetPieces 48 false :: rows) 25)) (by decide +kernel)

theorem chunk27 : total (part (targetPieces 48 false :: rows) 27) = 0 := checked (E := (part (targetPieces 48 false :: rows) 27)) (by decide +kernel)

private theorem chunk29_0 :
    check (part ((part (targetPieces 48 false :: rows) 29).map refineEq) 0) = true := by decide +kernel

private theorem chunk29_1 :
    check (part ((part (targetPieces 48 false :: rows) 29).map refineEq) 1) = true := by decide +kernel

private theorem chunk29_2 :
    check (part ((part (targetPieces 48 false :: rows) 29).map refineEq) 2) = true := by decide +kernel

theorem chunk29 : total (part (targetPieces 48 false :: rows) 29) = 0 := by
  apply refine_zero
  intro i
  fin_cases i
  · exact chunk29_0
  · exact chunk29_1
  · exact chunk29_2

private theorem chunk31_0 :
    check (part ((part (targetPieces 48 false :: rows) 31).map refineEq) 0) = true := by decide +kernel

private theorem chunk31_1 :
    check (part ((part (targetPieces 48 false :: rows) 31).map refineEq) 1) = true := by decide +kernel

private theorem chunk31_2 :
    check (part ((part (targetPieces 48 false :: rows) 31).map refineEq) 2) = true := by decide +kernel

theorem chunk31 : total (part (targetPieces 48 false :: rows) 31) = 0 := by
  apply refine_zero
  intro i
  fin_cases i
  · exact chunk31_0
  · exact chunk31_1
  · exact chunk31_2

end Turns.Reversal.Conv.QN8
