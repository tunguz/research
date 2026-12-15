import EvansScaleTest

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 120000000
namespace PC3461.Evans.Symbol

theorem alignedO : ∀ i, Aligned .outer i := by decide +kernel

#print axioms alignedO
end PC3461.Evans.Symbol
