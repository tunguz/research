import EvansGaugeSymbol

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 210000000
namespace PC3461.Evans.Symbol

theorem pure12 : ∀ i j, pureCheck 12 i j = true := by decide +kernel

#print axioms pure12
end PC3461.Evans.Symbol
