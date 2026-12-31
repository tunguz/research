import Turns.ReversalWalkAuthenticate
import Turns.ReversalWalkPeelSmall
import Turns.ReversalWalkTest8
import Turns.ReversalWalkTest10
import Turns.ReversalWalkTest12
import Turns.ReversalWalkTest14

/-! Coefficientwise identification of the archived homogeneous rows. -/
namespace Turns.Reversal.Poles.Finite
open Packed
set_option maxRecDepth 4000
set_option maxHeartbeats 500000
set_option Elab.async false

theorem rooted_8 : row rootedRows 8 = polynomial F8 :=
  authenticate (m := modulus 8) (w := direction 8)
    (by unfold active; decide) (concrete_homogeneous 8 (by unfold active; decide) (by decide))
    separate_8 (by decide) (by decide)
    (ordinary_test (k := 1) (l := 4) (by decide) (by decide) (by decide) test_8_0)
    (ordinary_test (k := 1) (l := 4) (by decide) (by decide) (by decide) test_8_1)
    (ordinary_test (k := 1) (l := 4) (by decide) (by decide) (by decide) test_8_2)

theorem rooted_10 : row rootedRows 10 = polynomial F10 :=
  authenticate (m := modulus 10) (w := direction 10)
    (by unfold active; decide) (concrete_homogeneous 10 (by unfold active; decide) (by decide))
    separate_10 (by decide) (by decide)
    (ordinary_test (k := 1) (l := 5) (by decide) (by decide) (by decide) test_10_0)
    (ordinary_test (k := 1) (l := 5) (by decide) (by decide) (by decide) test_10_1)
    (ordinary_test (k := 1) (l := 5) (by decide) (by decide) (by decide) test_10_2)

theorem rooted_12 : row rootedRows 12 = polynomial F12 :=
  authenticate (m := modulus 4) (w := direction 4)
    (by unfold active; decide) (concrete_homogeneous 12 (by unfold active; decide) (by decide))
    separate_4 (by decide) (by decide)
    (ordinary_test (k := 3) (l := 6) (by decide) (by decide) (by decide) test_12_0)
    (ordinary_test (k := 3) (l := 6) (by decide) (by decide) (by decide) test_12_1)
    (ordinary_test (k := 3) (l := 6) (by decide) (by decide) (by decide) test_12_2)

theorem rooted_14 : row rootedRows 14 = polynomial F14 :=
  authenticate (m := modulus 14) (w := direction 14)
    (by unfold active; decide) (concrete_homogeneous 14 (by unfold active; decide) (by decide))
    separate_14 (by decide) (by decide)
    (ordinary_test (k := 1) (l := 7) (by decide) (by decide) (by decide) test_14_0)
    (ordinary_test (k := 1) (l := 7) (by decide) (by decide) (by decide) test_14_1)
    (ordinary_test (k := 1) (l := 7) (by decide) (by decide) (by decide) test_14_2)

end Turns.Reversal.Poles.Finite
