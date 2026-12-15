import EvansScaleTest

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 120000000
namespace PC3461.Evans.Symbol

theorem alignedI : ∀ i, Aligned .inner i := by decide +kernel

#print axioms alignedI
end PC3461.Evans.Symbol
