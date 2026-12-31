import Turns.ReversalRepeatFinMinus
import Turns.ReversalRepeatFinTargets
import Turns.ReversalRepeatFinBuckets

/-! # Checking the secondary products for minus -/
noncomputable section
namespace Turns.Reversal.Poles.Secondary
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem checkMinus0 :
    Conv.check (Conv.part ((targetMinus :: eqsMinus).map (partition 8)) 0) = true :=
  by decide +kernel

private theorem checkMinus1 :
    Conv.check (Conv.part ((targetMinus :: eqsMinus).map (partition 8)) 1) = true :=
  by decide +kernel

private theorem checkMinus2 :
    Conv.check (Conv.part ((targetMinus :: eqsMinus).map (partition 8)) 2) = true :=
  by decide +kernel

private theorem checkMinus3 :
    Conv.check (Conv.part ((targetMinus :: eqsMinus).map (partition 8)) 3) = true :=
  by decide +kernel

private theorem checkMinus4 :
    Conv.check (Conv.part ((targetMinus :: eqsMinus).map (partition 8)) 4) = true :=
  by decide +kernel

private theorem checkMinus5 :
    Conv.check (Conv.part ((targetMinus :: eqsMinus).map (partition 8)) 5) = true :=
  by decide +kernel

private theorem checkMinus6 :
    Conv.check (Conv.part ((targetMinus :: eqsMinus).map (partition 8)) 6) = true :=
  by decide +kernel

private theorem checkMinus7 :
    Conv.check (Conv.part ((targetMinus :: eqsMinus).map (partition 8)) 7) = true :=
  by decide +kernel

theorem productMinus :
    ((targetMinus :: eqsMinus).map fun e => e.left * e.right).sum = 0 := by
  apply partition_ok (n := 8)
  intro i
  fin_cases i
  · exact checkMinus0
  · exact checkMinus1
  · exact checkMinus2
  · exact checkMinus3
  · exact checkMinus4
  · exact checkMinus5
  · exact checkMinus6
  · exact checkMinus7

end Turns.Reversal.Poles.Secondary
