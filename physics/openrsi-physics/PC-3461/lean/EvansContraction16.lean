import EvansRicci

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 150000000
namespace PC3461.Evans.Symbol

theorem contraction16 : ∀ i j, correct 16 i j = true := by decide +kernel

#print axioms contraction16
end PC3461.Evans.Symbol
