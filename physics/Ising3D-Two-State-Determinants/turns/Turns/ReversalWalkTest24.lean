import Turns.ReversalWalkPackDP
import Turns.ReversalWalkArchive

/-! Exact matrix checks on the three separating projections at length 24. -/
namespace Turns.Reversal.Packed

set_option maxHeartbeats 0
set_option maxRecDepth 500000
set_option Elab.async false

theorem test_24_0 :
    DP (modulus 8) (twist (modulus 8) 3 (direction 8 0)) 12 =
      archive (modulus 8) (direction 8 0) Poles.Finite.F24 := by decide +kernel

theorem test_24_1 :
    DP (modulus 8) (twist (modulus 8) 3 (direction 8 1)) 12 =
      archive (modulus 8) (direction 8 1) Poles.Finite.F24 := by decide +kernel

theorem test_24_2 :
    DP (modulus 8) (twist (modulus 8) 3 (direction 8 2)) 12 =
      archive (modulus 8) (direction 8 2) Poles.Finite.F24 := by decide +kernel

end Turns.Reversal.Packed
