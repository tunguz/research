import Turns.ReversalWalkPeel
import Turns.ReversalWalkWeights

/-! Separation of cyclic projections by finite checks. -/
namespace Turns.Reversal.Packed

set_option maxRecDepth 500000
set_option maxHeartbeats 10000000

theorem separate_4 : Separating (support 4) (modulus 4) (direction 4) := by
  apply peelCheck_sound (hash := fun j => bucket (modulus 4) (direction 4 j)) (rounds := 3)
  decide +kernel

theorem separate_6 : Separating (support 6) (modulus 6) (direction 6) := by
  apply peelCheck_sound (hash := fun j => bucket (modulus 6) (direction 6 j)) (rounds := 3)
  decide +kernel

theorem separate_8 : Separating (support 8) (modulus 8) (direction 8) := by
  apply peelCheck_sound (hash := fun j => bucket (modulus 8) (direction 8 j)) (rounds := 3)
  decide +kernel

theorem separate_10 : Separating (support 10) (modulus 10) (direction 10) := by
  apply peelCheck_sound (hash := fun j => bucket (modulus 10) (direction 10 j)) (rounds := 7)
  decide +kernel

theorem separate_14 : Separating (support 14) (modulus 14) (direction 14) := by
  apply peelCheck_sound (hash := fun j => bucket (modulus 14) (direction 14 j)) (rounds := 4)
  decide +kernel

end Turns.Reversal.Packed
