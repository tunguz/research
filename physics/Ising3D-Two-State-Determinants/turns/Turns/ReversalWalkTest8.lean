import Turns.ReversalWalkPackDP
import Turns.ReversalWalkArchive

/-! Exact matrix checks on the three separating projections at length 8. -/
namespace Turns.Reversal.Packed

set_option maxHeartbeats 0
set_option maxRecDepth 500000
set_option Elab.async false

theorem test_8_0 :
    DP (modulus 8) (twist (modulus 8) 1 (direction 8 0)) 4 =
      archive (modulus 8) (direction 8 0) Poles.Finite.F8 := by decide +kernel

theorem test_8_1 :
    DP (modulus 8) (twist (modulus 8) 1 (direction 8 1)) 4 =
      archive (modulus 8) (direction 8 1) Poles.Finite.F8 := by decide +kernel

theorem test_8_2 :
    DP (modulus 8) (twist (modulus 8) 1 (direction 8 2)) 4 =
      archive (modulus 8) (direction 8 2) Poles.Finite.F8 := by decide +kernel

end Turns.Reversal.Packed
