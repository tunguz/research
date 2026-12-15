import EvansGrid
import EvansSampleO0

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 80000000
namespace PC3461.Evans.Pack
open EvansSampleO0

theorem gridO0 : GridTest .outer sampleLower a g := by decide +kernel

#print axioms gridO0
end PC3461.Evans.Pack
