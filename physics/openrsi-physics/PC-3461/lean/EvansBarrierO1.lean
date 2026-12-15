import EvansPrefixes
import EvansSampleO1

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 60000000
namespace PC3461.Evans.Pack
open EvansSampleO1

theorem safeO1 : enough outer a g := by decide +kernel

#print axioms safeO1
end PC3461.Evans.Pack
