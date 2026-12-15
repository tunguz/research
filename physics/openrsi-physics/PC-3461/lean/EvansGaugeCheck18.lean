import EvansGaugeSymbol

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 210000000
namespace PC3461.Evans.Symbol

theorem pure18 : ∀ i j, pureCheck 18 i j = true := by decide +kernel

#print axioms pure18
end PC3461.Evans.Symbol
