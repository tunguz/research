import Turns.ReversalFiniteQN8
import Turns.ReversalFiniteRefine

/-! # Kernel multiplication, q = -8, block A -/
noncomputable section
namespace Turns.Reversal.Conv.QN8
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false

theorem chunk0 : total (part (targetPieces 48 false :: rows) 0) = 0 := checked (E := (part (targetPieces 48 false :: rows) 0)) (by decide +kernel)

theorem chunk2 : total (part (targetPieces 48 false :: rows) 2) = 0 := checked (E := (part (targetPieces 48 false :: rows) 2)) (by decide +kernel)

theorem chunk4 : total (part (targetPieces 48 false :: rows) 4) = 0 := checked (E := (part (targetPieces 48 false :: rows) 4)) (by decide +kernel)

theorem chunk6 : total (part (targetPieces 48 false :: rows) 6) = 0 := checked (E := (part (targetPieces 48 false :: rows) 6)) (by decide +kernel)

theorem chunk8 : total (part (targetPieces 48 false :: rows) 8) = 0 := checked (E := (part (targetPieces 48 false :: rows) 8)) (by decide +kernel)

theorem chunk10 : total (part (targetPieces 48 false :: rows) 10) = 0 := checked (E := (part (targetPieces 48 false :: rows) 10)) (by decide +kernel)

private theorem chunk12_0 :
    check (part ((part (targetPieces 48 false :: rows) 12).map refineEq) 0) = true := by decide +kernel

private theorem chunk12_1 :
    check (part ((part (targetPieces 48 false :: rows) 12).map refineEq) 1) = true := by decide +kernel

private theorem chunk12_2 :
    check (part ((part (targetPieces 48 false :: rows) 12).map refineEq) 2) = true := by decide +kernel

theorem chunk12 : total (part (targetPieces 48 false :: rows) 12) = 0 := by
  apply refine_zero
  intro i
  fin_cases i
  · exact chunk12_0
  · exact chunk12_1
  · exact chunk12_2

private theorem chunk14_0 :
    check (part ((part (targetPieces 48 false :: rows) 14).map refineEq) 0) = true := by decide +kernel

private theorem chunk14_1 :
    check (part ((part (targetPieces 48 false :: rows) 14).map refineEq) 1) = true := by decide +kernel

private theorem chunk14_2 :
    check (part ((part (targetPieces 48 false :: rows) 14).map refineEq) 2) = true := by decide +kernel

theorem chunk14 : total (part (targetPieces 48 false :: rows) 14) = 0 := by
  apply refine_zero
  intro i
  fin_cases i
  · exact chunk14_0
  · exact chunk14_1
  · exact chunk14_2

end Turns.Reversal.Conv.QN8
