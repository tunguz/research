import Turns.ReversalRepeatFinTransCalc
import Turns.ReversalRepeatFinData

/-! # Verification of the Negative secondary chart -/
namespace Turns.Reversal.Poles.Secondary.Trans
set_option maxRecDepth 500000
set_option maxHeartbeats 0
set_option Elab.async false

theorem agreeNegative : agreement (-1) ((orders (-1)).take 6) ((rows (-1)).take 6) = true := by
  decide +kernel

end Turns.Reversal.Poles.Secondary.Trans
