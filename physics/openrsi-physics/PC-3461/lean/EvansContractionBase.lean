import EvansRicci

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 150000000
namespace PC3461.Evans.Symbol

theorem contractionBase : ∀ i j, (contracted 0 i j).base.test layout = true := by decide +kernel

#print axioms contractionBase
end PC3461.Evans.Symbol
