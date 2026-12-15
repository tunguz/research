import EvansGrid
import EvansSampleO1

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 80000000
namespace PC3461.Evans.Pack
open EvansSampleO1

theorem gridO1 : GridTest .outer sampleUpper a g := by decide +kernel

#print axioms gridO1
end PC3461.Evans.Pack
