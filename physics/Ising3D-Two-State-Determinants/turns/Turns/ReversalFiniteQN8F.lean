import Turns.ReversalFiniteQN8
import Turns.ReversalFiniteRefine

/-! # Kernel multiplication, q = -8, block F -/
noncomputable section
namespace Turns.Reversal.Conv.QN8
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false

theorem chunk33 : total (part (targetPieces 48 false :: rows) 33) = 0 := checked (E := (part (targetPieces 48 false :: rows) 33)) (by decide +kernel)

theorem chunk35 : total (part (targetPieces 48 false :: rows) 35) = 0 := checked (E := (part (targetPieces 48 false :: rows) 35)) (by decide +kernel)

theorem chunk37 : total (part (targetPieces 48 false :: rows) 37) = 0 := checked (E := (part (targetPieces 48 false :: rows) 37)) (by decide +kernel)

theorem chunk39 : total (part (targetPieces 48 false :: rows) 39) = 0 := checked (E := (part (targetPieces 48 false :: rows) 39)) (by decide +kernel)

theorem chunk41 : total (part (targetPieces 48 false :: rows) 41) = 0 := checked (E := (part (targetPieces 48 false :: rows) 41)) (by decide +kernel)

theorem chunk43 : total (part (targetPieces 48 false :: rows) 43) = 0 := checked (E := (part (targetPieces 48 false :: rows) 43)) (by decide +kernel)

private theorem chunk45_0 :
    check (part ((part (targetPieces 48 false :: rows) 45).map refineEq) 0) = true := by decide +kernel

private theorem chunk45_1 :
    check (part ((part (targetPieces 48 false :: rows) 45).map refineEq) 1) = true := by decide +kernel

private theorem chunk45_2 :
    check (part ((part (targetPieces 48 false :: rows) 45).map refineEq) 2) = true := by decide +kernel

theorem chunk45 : total (part (targetPieces 48 false :: rows) 45) = 0 := by
  apply refine_zero
  intro i
  fin_cases i
  · exact chunk45_0
  · exact chunk45_1
  · exact chunk45_2

private theorem chunk47_0 :
    check (part ((part (targetPieces 48 false :: rows) 47).map refineEq) 0) = true := by decide +kernel

private theorem chunk47_1 :
    check (part ((part (targetPieces 48 false :: rows) 47).map refineEq) 1) = true := by decide +kernel

private theorem chunk47_2 :
    check (part ((part (targetPieces 48 false :: rows) 47).map refineEq) 2) = true := by decide +kernel

theorem chunk47 : total (part (targetPieces 48 false :: rows) 47) = 0 := by
  apply refine_zero
  intro i
  fin_cases i
  · exact chunk47_0
  · exact chunk47_1
  · exact chunk47_2

end Turns.Reversal.Conv.QN8
