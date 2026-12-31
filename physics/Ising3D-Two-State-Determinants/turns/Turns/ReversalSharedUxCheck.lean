import Turns.ReversalSharedUxBridge

/-! # Check all six binomial shifts as exact sparse integer identities. -/
namespace Turns.Reversal.Shared.Ux
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false

theorem check6 : check P6 L6 11 1 = true := by decide +kernel
theorem check8 : check P8 L8 125 2 = true := by decide +kernel
theorem check10 : check P10 L10 1650 3 = true := by decide +kernel
theorem check12 : check P12 L12 24044 4 = true := by decide +kernel
theorem check14 : check P14 L14 372365 5 = true := by decide +kernel
theorem check16 : check P16 L16 6019677 6 = true := by decide +kernel

end Turns.Reversal.Shared.Ux
