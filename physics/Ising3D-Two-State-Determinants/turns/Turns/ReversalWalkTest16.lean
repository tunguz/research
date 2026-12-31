import Turns.ReversalWalkPackDP
import Turns.ReversalWalkArchive

/-! Exact matrix checks on the three separating projections at length 16. -/
namespace Turns.Reversal.Packed

set_option maxHeartbeats 0
set_option maxRecDepth 500000
set_option Elab.async false

theorem test_16_0 :
    DP (modulus 16) (twist (modulus 16) 1 (direction 16 0)) 8 =
      archive (modulus 16) (direction 16 0) Poles.Finite.F16 := by decide +kernel

theorem test_16_1 :
    DP (modulus 16) (twist (modulus 16) 1 (direction 16 1)) 8 =
      archive (modulus 16) (direction 16 1) Poles.Finite.F16 := by decide +kernel

theorem test_16_2 :
    DP (modulus 16) (twist (modulus 16) 1 (direction 16 2)) 8 =
      archive (modulus 16) (direction 16 2) Poles.Finite.F16 := by decide +kernel

end Turns.Reversal.Packed
