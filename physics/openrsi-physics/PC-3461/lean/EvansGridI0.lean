import EvansGrid
import EvansSampleI0

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 80000000
namespace PC3461.Evans.Pack
open EvansSampleI0

theorem gridI0 : GridTest .inner sampleLower a g := by decide +kernel

#print axioms gridI0
end PC3461.Evans.Pack
