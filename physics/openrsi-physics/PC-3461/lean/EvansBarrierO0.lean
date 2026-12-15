import EvansPrefixes
import EvansSampleO0

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 60000000
namespace PC3461.Evans.Pack
open EvansSampleO0

theorem safeO0 : enough outer a g := by decide +kernel

#print axioms safeO0
end PC3461.Evans.Pack
