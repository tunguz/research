import Turns.ReversalStraightFirstFacePattern
import Turns.ReversalStraightConvSimple
import Turns.ReversalStraightPairFinish

/-!
# First straight face from the Taylor determinant

The exact first and second principal parts away from the two admissible
supports. Arbitrarily high radial moments are covered by `linear_simple`.
The quadratic face combines the single-axis pole bound with the explicit
two-axis projection.
-/

namespace Turns.Reversal.Straight.First.Face

theorem pattern (K : Type*) [NormedField K] [CharZero K] :
    First.Pattern (Taylor.principal K Taylor.box) :=
  pattern_of (linear_simple K) (q_square_simple K)

end Turns.Reversal.Straight.First.Face
