import Turns.ReversalWalkAuthenticate
import Turns.ReversalWalkPeelSmall
import Turns.ReversalWalkTest30

/-! Coefficientwise identification of the archived homogeneous rows. -/
namespace Turns.Reversal.Poles.Finite
open Packed
set_option maxRecDepth 4000
set_option maxHeartbeats 500000
set_option Elab.async false

theorem rooted_30 : row rootedRows 30 = polynomial F30 :=
  authenticate (m := modulus 10) (w := direction 10)
    (by unfold active; decide) (concrete_homogeneous 30 (by unfold active; decide) (by decide))
    separate_10 (by decide) (by decide)
    (ordinary_test (k := 3) (l := 15) (by decide) (by decide) (by decide) test_30_0)
    (ordinary_test (k := 3) (l := 15) (by decide) (by decide) (by decide) test_30_1)
    (ordinary_test (k := 3) (l := 15) (by decide) (by decide) (by decide) test_30_2)

end Turns.Reversal.Poles.Finite
