import Turns.ReversalRepeatFinAssemble
import Turns.ReversalWalkRows

/-!
# The complete secondary residue calculation at the prime three

In the two nonzero pressure charts the auxiliary homogenizing variable
has fifteenth or fourteenth power in the walk ideal, respectively.
At a normalized point that variable equals one, ruling out both charts.
In the remaining chart the same check gives powers of E, G and D − M.
The proof works over arbitrary residue extensions in characteristic three.
-/
namespace Turns.Reversal.Poles

theorem repeated_finite {K : Type*} [NormedField K] [CharZero K] [IsUltrametricDist K]
    (h₃ : ‖(3 : K)‖ < 1) : RepeatFinite K :=
  repeated_finite_of Finite.rooted_archive Finite.rooted_22 h₃

end Turns.Reversal.Poles
