import Turns.ReversalFiniteQN8
import Turns.ReversalFiniteRefine

/-! # Kernel multiplication, q = -8, block E -/
noncomputable section
namespace Turns.Reversal.Conv.QN8
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false

theorem chunk32 : total (part (targetPieces 48 false :: rows) 32) = 0 := checked (E := (part (targetPieces 48 false :: rows) 32)) (by decide +kernel)

theorem chunk34 : total (part (targetPieces 48 false :: rows) 34) = 0 := checked (E := (part (targetPieces 48 false :: rows) 34)) (by decide +kernel)

theorem chunk36 : total (part (targetPieces 48 false :: rows) 36) = 0 := checked (E := (part (targetPieces 48 false :: rows) 36)) (by decide +kernel)

theorem chunk38 : total (part (targetPieces 48 false :: rows) 38) = 0 := checked (E := (part (targetPieces 48 false :: rows) 38)) (by decide +kernel)

theorem chunk40 : total (part (targetPieces 48 false :: rows) 40) = 0 := checked (E := (part (targetPieces 48 false :: rows) 40)) (by decide +kernel)

theorem chunk42 : total (part (targetPieces 48 false :: rows) 42) = 0 := checked (E := (part (targetPieces 48 false :: rows) 42)) (by decide +kernel)

private theorem chunk44_0 :
    check (part ((part (targetPieces 48 false :: rows) 44).map refineEq) 0) = true := by decide +kernel

private theorem chunk44_1 :
    check (part ((part (targetPieces 48 false :: rows) 44).map refineEq) 1) = true := by decide +kernel

private theorem chunk44_2 :
    check (part ((part (targetPieces 48 false :: rows) 44).map refineEq) 2) = true := by decide +kernel

theorem chunk44 : total (part (targetPieces 48 false :: rows) 44) = 0 := by
  apply refine_zero
  intro i
  fin_cases i
  · exact chunk44_0
  · exact chunk44_1
  · exact chunk44_2

private theorem chunk46_0 :
    check (part ((part (targetPieces 48 false :: rows) 46).map refineEq) 0) = true := by decide +kernel

private theorem chunk46_1 :
    check (part ((part (targetPieces 48 false :: rows) 46).map refineEq) 1) = true := by decide +kernel

private theorem chunk46_2 :
    check (part ((part (targetPieces 48 false :: rows) 46).map refineEq) 2) = true := by decide +kernel

theorem chunk46 : total (part (targetPieces 48 false :: rows) 46) = 0 := by
  apply refine_zero
  intro i
  fin_cases i
  · exact chunk46_0
  · exact chunk46_1
  · exact chunk46_2

end Turns.Reversal.Conv.QN8
