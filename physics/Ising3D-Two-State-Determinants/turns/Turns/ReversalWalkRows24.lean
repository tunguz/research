import Turns.ReversalWalkAuthenticate
import Turns.ReversalWalkPeelSmall
import Turns.ReversalWalkTest24

/-! Coefficientwise identification of the archived homogeneous rows. -/
namespace Turns.Reversal.Poles.Finite
open Packed
set_option maxRecDepth 4000
set_option maxHeartbeats 500000
set_option Elab.async false

theorem rooted_24 : row rootedRows 24 = polynomial F24 :=
  authenticate (m := modulus 8) (w := direction 8)
    (by unfold active; decide) (concrete_homogeneous 24 (by unfold active; decide) (by decide))
    separate_8 (by decide) (by decide)
    (ordinary_test (k := 3) (l := 12) (by decide) (by decide) (by decide) test_24_0)
    (ordinary_test (k := 3) (l := 12) (by decide) (by decide) (by decide) test_24_1)
    (ordinary_test (k := 3) (l := 12) (by decide) (by decide) (by decide) test_24_2)

end Turns.Reversal.Poles.Finite
