import Turns.ReversalWalkAuthenticate
import Turns.ReversalWalkPeelSmall
import Turns.ReversalWalkPeel16
import Turns.ReversalWalkTest16

/-! Coefficientwise identification of the archived homogeneous rows. -/
namespace Turns.Reversal.Poles.Finite
open Packed
set_option maxRecDepth 4000
set_option maxHeartbeats 500000
set_option Elab.async false

theorem rooted_16 : row rootedRows 16 = polynomial F16 :=
  authenticate (m := modulus 16) (w := direction 16)
    (by unfold active; decide) (concrete_homogeneous 16 (by unfold active; decide) (by decide))
    separate_16 (by decide) (by decide)
    (ordinary_test (k := 1) (l := 8) (by decide) (by decide) (by decide) test_16_0)
    (ordinary_test (k := 1) (l := 8) (by decide) (by decide) (by decide) test_16_1)
    (ordinary_test (k := 1) (l := 8) (by decide) (by decide) (by decide) test_16_2)

end Turns.Reversal.Poles.Finite
