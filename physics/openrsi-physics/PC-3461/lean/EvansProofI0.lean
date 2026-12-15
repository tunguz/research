import EvansFinish
import EvansSampleI0All
import EvansGridI0
import EvansBarrierI0

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 60000000
namespace PC3461.Evans.Pack
open EvansSampleI0

theorem beginI0 : FirstTest .inner sampleLower start0 := by decide +kernel

theorem endI0 : LastTest .inner sampleLower finish18 boxLo := by decide +kernel

theorem provedI0 : Measured .inner lowRate boxLo := by
  have h := tracked low_accurate coarse gridI0
  exact measured low_accurate h through18 (by decide)
    (fence h safeI0 (inner_leading _) inner_sizes) beginI0 endI0

#print axioms provedI0
end PC3461.Evans.Pack
