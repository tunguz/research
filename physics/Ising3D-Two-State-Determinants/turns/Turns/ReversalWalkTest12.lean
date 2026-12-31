import Turns.ReversalWalkPackDP
import Turns.ReversalWalkArchive

/-! Exact matrix checks on the three separating projections at length 12. -/
namespace Turns.Reversal.Packed

set_option maxHeartbeats 0
set_option maxRecDepth 500000
set_option Elab.async false

theorem test_12_0 :
    DP (modulus 4) (twist (modulus 4) 3 (direction 4 0)) 6 =
      archive (modulus 4) (direction 4 0) Poles.Finite.F12 := by decide +kernel

theorem test_12_1 :
    DP (modulus 4) (twist (modulus 4) 3 (direction 4 1)) 6 =
      archive (modulus 4) (direction 4 1) Poles.Finite.F12 := by decide +kernel

theorem test_12_2 :
    DP (modulus 4) (twist (modulus 4) 3 (direction 4 2)) 6 =
      archive (modulus 4) (direction 4 2) Poles.Finite.F12 := by decide +kernel

end Turns.Reversal.Packed
