import Turns.ReversalWalkAuthenticate
import Turns.ReversalWalkPeelSmall
import Turns.ReversalWalkExtra
import Turns.ReversalWalkPeel22
import Turns.ReversalWalkTest22

/-! Coefficientwise identification of the archived homogeneous rows. -/
namespace Turns.Reversal.Poles.Finite
open Packed
set_option maxRecDepth 4000
set_option maxHeartbeats 500000
set_option Elab.async false

theorem rooted_22 : row rootedRows 22 = polynomial F22 :=
  authenticate (m := modulus 22) (w := direction 22)
    (by unfold active; decide) F22_weight
    separate_22 (by decide) (by decide)
    (ordinary_test (k := 1) (l := 11) (by decide) (by decide) (by decide) test_22_0)
    (ordinary_test (k := 1) (l := 11) (by decide) (by decide) (by decide) test_22_1)
    (ordinary_test (k := 1) (l := 11) (by decide) (by decide) (by decide) test_22_2)

end Turns.Reversal.Poles.Finite
