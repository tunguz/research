import EvansPrefixes
import EvansSampleI0

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 60000000
namespace PC3461.Evans.Pack
open EvansSampleI0

theorem safeI0 : enough inner a g := by decide +kernel

#print axioms safeI0
end PC3461.Evans.Pack
