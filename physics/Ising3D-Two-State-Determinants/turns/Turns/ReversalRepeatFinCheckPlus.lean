import Turns.ReversalRepeatFinPlus
import Turns.ReversalRepeatFinTargets
import Turns.ReversalRepeatFinBuckets

/-! # Checking the secondary products for plus -/
noncomputable section
namespace Turns.Reversal.Poles.Secondary
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

private theorem checkPlus0 :
    Conv.check (Conv.part ((targetPlus :: eqsPlus).map (partition 8)) 0) = true :=
  by decide +kernel

private theorem checkPlus1 :
    Conv.check (Conv.part ((targetPlus :: eqsPlus).map (partition 8)) 1) = true :=
  by decide +kernel

private theorem checkPlus2 :
    Conv.check (Conv.part ((targetPlus :: eqsPlus).map (partition 8)) 2) = true :=
  by decide +kernel

private theorem checkPlus3 :
    Conv.check (Conv.part ((targetPlus :: eqsPlus).map (partition 8)) 3) = true :=
  by decide +kernel

private theorem checkPlus4 :
    Conv.check (Conv.part ((targetPlus :: eqsPlus).map (partition 8)) 4) = true :=
  by decide +kernel

private theorem checkPlus5 :
    Conv.check (Conv.part ((targetPlus :: eqsPlus).map (partition 8)) 5) = true :=
  by decide +kernel

private theorem checkPlus6 :
    Conv.check (Conv.part ((targetPlus :: eqsPlus).map (partition 8)) 6) = true :=
  by decide +kernel

private theorem checkPlus7 :
    Conv.check (Conv.part ((targetPlus :: eqsPlus).map (partition 8)) 7) = true :=
  by decide +kernel

theorem productPlus :
    ((targetPlus :: eqsPlus).map fun e => e.left * e.right).sum = 0 := by
  apply partition_ok (n := 8)
  intro i
  fin_cases i
  · exact checkPlus0
  · exact checkPlus1
  · exact checkPlus2
  · exact checkPlus3
  · exact checkPlus4
  · exact checkPlus5
  · exact checkPlus6
  · exact checkPlus7

end Turns.Reversal.Poles.Secondary
