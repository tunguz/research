import EvansPrefixes
import EvansSampleI1

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 60000000
namespace PC3461.Evans.Pack
open EvansSampleI1

theorem safeI1 : enough inner a g := by decide +kernel

#print axioms safeI1
end PC3461.Evans.Pack
