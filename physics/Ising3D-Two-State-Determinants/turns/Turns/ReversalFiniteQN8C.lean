import Turns.ReversalFiniteQN8
import Turns.ReversalFiniteRefine

/-! # Kernel multiplication, q = -8, block C -/
noncomputable section
namespace Turns.Reversal.Conv.QN8
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false

theorem chunk16 : total (part (targetPieces 48 false :: rows) 16) = 0 := checked (E := (part (targetPieces 48 false :: rows) 16)) (by decide +kernel)

theorem chunk18 : total (part (targetPieces 48 false :: rows) 18) = 0 := checked (E := (part (targetPieces 48 false :: rows) 18)) (by decide +kernel)

theorem chunk20 : total (part (targetPieces 48 false :: rows) 20) = 0 := checked (E := (part (targetPieces 48 false :: rows) 20)) (by decide +kernel)

theorem chunk22 : total (part (targetPieces 48 false :: rows) 22) = 0 := checked (E := (part (targetPieces 48 false :: rows) 22)) (by decide +kernel)

theorem chunk24 : total (part (targetPieces 48 false :: rows) 24) = 0 := checked (E := (part (targetPieces 48 false :: rows) 24)) (by decide +kernel)

theorem chunk26 : total (part (targetPieces 48 false :: rows) 26) = 0 := checked (E := (part (targetPieces 48 false :: rows) 26)) (by decide +kernel)

private theorem chunk28_0 :
    check (part ((part (targetPieces 48 false :: rows) 28).map refineEq) 0) = true := by decide +kernel

private theorem chunk28_1 :
    check (part ((part (targetPieces 48 false :: rows) 28).map refineEq) 1) = true := by decide +kernel

private theorem chunk28_2 :
    check (part ((part (targetPieces 48 false :: rows) 28).map refineEq) 2) = true := by decide +kernel

theorem chunk28 : total (part (targetPieces 48 false :: rows) 28) = 0 := by
  apply refine_zero
  intro i
  fin_cases i
  · exact chunk28_0
  · exact chunk28_1
  · exact chunk28_2

private theorem chunk30_0 :
    check (part ((part (targetPieces 48 false :: rows) 30).map refineEq) 0) = true := by decide +kernel

private theorem chunk30_1 :
    check (part ((part (targetPieces 48 false :: rows) 30).map refineEq) 1) = true := by decide +kernel

private theorem chunk30_2 :
    check (part ((part (targetPieces 48 false :: rows) 30).map refineEq) 2) = true := by decide +kernel

theorem chunk30 : total (part (targetPieces 48 false :: rows) 30) = 0 := by
  apply refine_zero
  intro i
  fin_cases i
  · exact chunk30_0
  · exact chunk30_1
  · exact chunk30_2

end Turns.Reversal.Conv.QN8
