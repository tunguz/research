import Turns.ReversalRepeatFinApply
import Turns.ReversalRepeatFinTrans

/-!
# From the authenticated archive to the second scale

The archived polynomials here are the primary, pre-substitution rows.
Both the secondary substitutions and the ideal memberships are checked
downstream of this interface.
-/
namespace Turns.Reversal.Poles

variable {K : Type*} [NormedField K] [CharZero K] [IsUltrametricDist K]

theorem repeated_finite_of (ha : Finite.ArchiveRows rootedRows)
    (h22 : row rootedRows 22 = Finite.polynomial Finite.F22)
    (h₃ : ‖(3 : K)‖ < 1) : RepeatFinite K :=
  repeated_finite_of_rows (Secondary.transcription ha h22) h₃

end Turns.Reversal.Poles
