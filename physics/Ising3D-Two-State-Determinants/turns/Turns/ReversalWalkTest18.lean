import Turns.ReversalWalkTransfer18
import Turns.ReversalWalkArchive
import Turns.ReversalWalkExtra

/-! # Kernel evaluation of the three projections of the divided order-eighteen trace -/
namespace Turns.Reversal.Packed

set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem test_18_0 :
    packed18 (modulus 6) (twist (modulus 6) 3 (direction 6 0)) =
      archive (modulus 6) (direction 6 0) Poles.Finite.F18 := by decide +kernel

theorem test_18_1 :
    packed18 (modulus 6) (twist (modulus 6) 3 (direction 6 1)) =
      archive (modulus 6) (direction 6 1) Poles.Finite.F18 := by decide +kernel

theorem test_18_2 :
    packed18 (modulus 6) (twist (modulus 6) 3 (direction 6 2)) =
      archive (modulus 6) (direction 6 2) Poles.Finite.F18 := by decide +kernel

end Turns.Reversal.Packed
