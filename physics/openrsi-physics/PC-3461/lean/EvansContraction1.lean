import EvansRicci

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 150000000
namespace PC3461.Evans.Symbol

theorem contraction1 : ∀ i j, correct 1 i j = true := by decide +kernel

#print axioms contraction1
end PC3461.Evans.Symbol
