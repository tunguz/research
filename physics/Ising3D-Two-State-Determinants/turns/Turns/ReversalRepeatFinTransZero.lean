import Turns.ReversalRepeatFinTransCalc
import Turns.ReversalRepeatFinData

/-! # Verification of the Zero secondary chart -/
namespace Turns.Reversal.Poles.Secondary.Trans
set_option maxRecDepth 500000
set_option maxHeartbeats 0
set_option Elab.async false

theorem agreeZero : agreement (0) ((orders (0)).take 7) ((rows (0)).take 7) = true := by
  decide +kernel

end Turns.Reversal.Poles.Secondary.Trans
