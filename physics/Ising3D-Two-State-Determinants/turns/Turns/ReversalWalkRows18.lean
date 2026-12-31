import Turns.ReversalWalkAuthenticate
import Turns.ReversalWalkPeelSmall
import Turns.ReversalWalkExtra
import Turns.ReversalWalkTest18

/-! Coefficientwise identification of the archived homogeneous rows. -/
namespace Turns.Reversal.Poles.Finite
open Packed
set_option maxRecDepth 4000
set_option maxHeartbeats 500000
set_option Elab.async false

theorem rooted_18 : row rootedRows 18 = polynomial F18 :=
  authenticate (m := modulus 6) (w := direction 6)
    (by unfold active; decide) F18_weight
    separate_6 (by decide) (by decide)
    (divided_test test_18_0)
    (divided_test test_18_1)
    (divided_test test_18_2)

end Turns.Reversal.Poles.Finite
