import EvansGaugeSymbol

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 210000000
namespace PC3461.Evans.Symbol

theorem pure19 : ∀ i j, pureCheck 19 i j = true := by decide +kernel

#print axioms pure19
end PC3461.Evans.Symbol
