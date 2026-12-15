import EvansFinish
import EvansSampleO1All
import EvansGridO1
import EvansBarrierO1

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 60000000
namespace PC3461.Evans.Pack
open EvansSampleO1

theorem beginO1 : FirstTest .outer sampleUpper start0 := by decide +kernel

theorem endO1 : LastTest .outer sampleUpper finish6 boxHi := by decide +kernel

theorem provedO1 : Measured .outer highRate boxHi := by
  have h := tracked high_accurate coarse gridO1
  exact measured high_accurate h through6 (by decide)
    (fence h safeO1 (outer_leading _) outer_sizes) beginO1 endO1

#print axioms provedO1
end PC3461.Evans.Pack
