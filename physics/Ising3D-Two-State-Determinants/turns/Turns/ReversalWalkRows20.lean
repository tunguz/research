import Turns.ReversalWalkAuthenticate
import Turns.ReversalWalkPeelSmall
import Turns.ReversalWalkPeel20
import Turns.ReversalWalkTest20

/-! Coefficientwise identification of the archived homogeneous rows. -/
namespace Turns.Reversal.Poles.Finite
open Packed
set_option maxRecDepth 4000
set_option maxHeartbeats 500000
set_option Elab.async false

theorem rooted_20 : row rootedRows 20 = polynomial F20 :=
  authenticate (m := modulus 20) (w := direction 20)
    (by unfold active; decide) (concrete_homogeneous 20 (by unfold active; decide) (by decide))
    separate_20 (by decide) (by decide)
    (ordinary_test (k := 1) (l := 10) (by decide) (by decide) (by decide) test_20_0)
    (ordinary_test (k := 1) (l := 10) (by decide) (by decide) (by decide) test_20_1)
    (ordinary_test (k := 1) (l := 10) (by decide) (by decide) (by decide) test_20_2)

end Turns.Reversal.Poles.Finite
