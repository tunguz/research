import Turns.ReversalWalkPackDP
import Turns.ReversalWalkArchive

/-! Exact matrix checks on the three separating projections at length 30. -/
namespace Turns.Reversal.Packed

set_option maxHeartbeats 0
set_option maxRecDepth 500000
set_option Elab.async false

theorem test_30_0 :
    DP (modulus 10) (twist (modulus 10) 3 (direction 10 0)) 15 =
      archive (modulus 10) (direction 10 0) Poles.Finite.F30 := by decide +kernel

theorem test_30_1 :
    DP (modulus 10) (twist (modulus 10) 3 (direction 10 1)) 15 =
      archive (modulus 10) (direction 10 1) Poles.Finite.F30 := by decide +kernel

theorem test_30_2 :
    DP (modulus 10) (twist (modulus 10) 3 (direction 10 2)) 15 =
      archive (modulus 10) (direction 10 2) Poles.Finite.F30 := by decide +kernel

end Turns.Reversal.Packed
