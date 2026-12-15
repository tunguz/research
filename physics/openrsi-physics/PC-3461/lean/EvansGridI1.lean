import EvansGrid
import EvansSampleI1

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 80000000
namespace PC3461.Evans.Pack
open EvansSampleI1

theorem gridI1 : GridTest .inner sampleUpper a g := by decide +kernel

#print axioms gridI1
end PC3461.Evans.Pack
