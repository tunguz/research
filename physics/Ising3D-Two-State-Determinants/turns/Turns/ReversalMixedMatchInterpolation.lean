import Turns.ReversalMixedPhase
import Turns.ReversalMixedRational
import Turns.ReversalMixedRationalLead
import Turns.ReversalMixedMatchInverseMoving
import Turns.ReversalMixedSimple
import Turns.ReversalMixedInterpolate

/-!
# Interpolation of the three measurements with prescribed initial terms

All denominator powers are allowed. At degree zero we additionally
preserve the specializations used by the implicit system.
-/
noncomputable section
namespace Turns.ReversalMixed.Match
open Reversal.Poles Implicit

variable {K : Type*} [NormedField K] [IsUltrametricDist K] [CharZero K]

theorem interpolation (h₃ : ‖(3:K)‖ < 1) (n : ℕ) :
    Interpolation residue (precision K n) (readings K h₃) := by
  let _ := residue_char h₃
  refine ⟨first_approximable h₃ _, second_approximable h₃ _, moving_approximable h₃ _,
    fun x y z _ => readings_at_zero h₃ x y z, ?_, phaseInput h₃ _⟩
  intro s hs hz
  exact interpolate_moving _ hs hz unit_lift (moving_zero h₃)

end Turns.ReversalMixed.Match
