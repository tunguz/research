import EvansFinish
import EvansSampleI1All
import EvansGridI1
import EvansBarrierI1

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 60000000
namespace PC3461.Evans.Pack
open EvansSampleI1

theorem beginI1 : FirstTest .inner sampleUpper start0 := by decide +kernel

theorem endI1 : LastTest .inner sampleUpper finish18 boxHi := by decide +kernel

theorem provedI1 : Measured .inner highRate boxHi := by
  have h := tracked high_accurate coarse gridI1
  exact measured high_accurate h through18 (by decide)
    (fence h safeI1 (inner_leading _) inner_sizes) beginI1 endI1

#print axioms provedI1
end PC3461.Evans.Pack
