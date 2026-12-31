import Turns.ReversalWalkPackDP
import Turns.ReversalWalkArchive

/-! Exact matrix checks on the three separating projections at length 10. -/
namespace Turns.Reversal.Packed

set_option maxHeartbeats 0
set_option maxRecDepth 500000
set_option Elab.async false

theorem test_10_0 :
    DP (modulus 10) (twist (modulus 10) 1 (direction 10 0)) 5 =
      archive (modulus 10) (direction 10 0) Poles.Finite.F10 := by decide +kernel

theorem test_10_1 :
    DP (modulus 10) (twist (modulus 10) 1 (direction 10 1)) 5 =
      archive (modulus 10) (direction 10 1) Poles.Finite.F10 := by decide +kernel

theorem test_10_2 :
    DP (modulus 10) (twist (modulus 10) 1 (direction 10 2)) 5 =
      archive (modulus 10) (direction 10 2) Poles.Finite.F10 := by decide +kernel

end Turns.Reversal.Packed
