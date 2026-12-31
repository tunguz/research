import Turns.ReversalRepeatFinZero
import Turns.ReversalRepeatFinTargets
import Turns.ReversalRepeatFinBuckets

/-! # Checking the secondary products for zero -/
noncomputable section
namespace Turns.Reversal.Poles.Secondary
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

theorem productE :
    ((targetE :: eqsE).map fun e => e.left * e.right).sum = 0 :=
  Conv.checked (by decide +kernel)

theorem productD :
    ((targetD :: eqsD).map fun e => e.left * e.right).sum = 0 :=
  Conv.checked (by decide +kernel)

theorem productG :
    ((targetG :: eqsG).map fun e => e.left * e.right).sum = 0 :=
  Conv.checked (by decide +kernel)


end Turns.Reversal.Poles.Secondary
