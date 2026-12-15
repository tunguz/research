import EvansFinish
import EvansSampleO0All
import EvansGridO0
import EvansBarrierO0

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 60000000
namespace PC3461.Evans.Pack
open EvansSampleO0

theorem beginO0 : FirstTest .outer sampleLower start0 := by decide +kernel

theorem endO0 : LastTest .outer sampleLower finish6 boxLo := by decide +kernel

theorem provedO0 : Measured .outer lowRate boxLo := by
  have h := tracked low_accurate coarse gridO0
  exact measured low_accurate h through6 (by decide)
    (fence h safeO0 (outer_leading _) outer_sizes) beginO0 endO0

#print axioms provedO0
end PC3461.Evans.Pack
