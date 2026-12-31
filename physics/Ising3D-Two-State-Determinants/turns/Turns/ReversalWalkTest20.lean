import Turns.ReversalWalkPackDP
import Turns.ReversalWalkArchive
import Turns.ReversalWalkExtra

namespace Turns.Reversal.Packed

set_option maxRecDepth 500000
set_option Elab.async false
set_option maxHeartbeats 0

theorem test_20_0 : DP (modulus 20) (twist (modulus 20) 1 (direction 20 0)) 10 =
    archive (modulus 20) (direction 20 0) Poles.Finite.F20 := by decide +kernel

theorem test_20_1 : DP (modulus 20) (twist (modulus 20) 1 (direction 20 1)) 10 =
    archive (modulus 20) (direction 20 1) Poles.Finite.F20 := by decide +kernel

theorem test_20_2 : DP (modulus 20) (twist (modulus 20) 1 (direction 20 2)) 10 =
    archive (modulus 20) (direction 20 2) Poles.Finite.F20 := by decide +kernel

end Turns.Reversal.Packed
