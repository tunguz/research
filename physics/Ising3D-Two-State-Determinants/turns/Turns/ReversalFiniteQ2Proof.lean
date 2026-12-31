import Turns.ReversalFiniteQ2A
import Turns.ReversalFiniteQ2B
import Turns.ReversalFiniteQ2C
import Turns.ReversalFiniteQ2D
import Turns.ReversalFiniteQ2E
import Turns.ReversalFiniteQ2F

/-! # Combined multiplication check, q = 2 -/
noncomputable section
namespace Turns.Reversal.Conv.Q2
set_option maxHeartbeats 10000000

theorem complete (s : Fin 48) : total (part (targetPieces 48 false :: rows) s) = 0 := by
  fin_cases s
  · exact chunk0
  · exact chunk1
  · exact chunk2
  · exact chunk3
  · exact chunk4
  · exact chunk5
  · exact chunk6
  · exact chunk7
  · exact chunk8
  · exact chunk9
  · exact chunk10
  · exact chunk11
  · exact chunk12
  · exact chunk13
  · exact chunk14
  · exact chunk15
  · exact chunk16
  · exact chunk17
  · exact chunk18
  · exact chunk19
  · exact chunk20
  · exact chunk21
  · exact chunk22
  · exact chunk23
  · exact chunk24
  · exact chunk25
  · exact chunk26
  · exact chunk27
  · exact chunk28
  · exact chunk29
  · exact chunk30
  · exact chunk31
  · exact chunk32
  · exact chunk33
  · exact chunk34
  · exact chunk35
  · exact chunk36
  · exact chunk37
  · exact chunk38
  · exact chunk39
  · exact chunk40
  · exact chunk41
  · exact chunk42
  · exact chunk43
  · exact chunk44
  · exact chunk45
  · exact chunk46
  · exact chunk47
end Turns.Reversal.Conv.Q2
