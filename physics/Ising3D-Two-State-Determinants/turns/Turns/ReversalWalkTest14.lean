import Turns.ReversalWalkPackDP
import Turns.ReversalWalkArchive

/-! Exact matrix checks on the three separating projections at length 14. -/
namespace Turns.Reversal.Packed

set_option maxHeartbeats 0
set_option maxRecDepth 500000
set_option Elab.async false

theorem test_14_0 :
    DP (modulus 14) (twist (modulus 14) 1 (direction 14 0)) 7 =
      archive (modulus 14) (direction 14 0) Poles.Finite.F14 := by decide +kernel

theorem test_14_1 :
    DP (modulus 14) (twist (modulus 14) 1 (direction 14 1)) 7 =
      archive (modulus 14) (direction 14 1) Poles.Finite.F14 := by decide +kernel

theorem test_14_2 :
    DP (modulus 14) (twist (modulus 14) 1 (direction 14 2)) 7 =
      archive (modulus 14) (direction 14 2) Poles.Finite.F14 := by decide +kernel

end Turns.Reversal.Packed
