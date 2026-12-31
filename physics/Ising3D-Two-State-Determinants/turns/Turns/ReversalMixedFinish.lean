import Turns.ReversalMixedAnalytic
import Turns.ReversalMixedCubicComplete
import Turns.ReversalMixedPrincipal

/-!
# Exclusion of the mixed secondary pole in residue characteristic three

The complete leading trace expansion gives the reduced first equations.
For unequal residues of M and B the quadratic and cubic terms at the
common pole contradict one another. For equal nonzero residues, the
simultaneous comparison of the true principal coefficients with two
explicit branches at every precision forces one branch exactly. The
finite walk identities then rule out both branches.
-/
noncomputable section
namespace Turns.ReversalMixed
open Reversal.Poles
variable {K : Type*} [NormedField K] [IsUltrametricDist K] [CharZero K] [CompleteSpace K]
  {c : ℚ}

theorem analyticInput (x : RepeatScaled c K) (h₃ : ‖(3:K)‖ < 1) : AnalyticInput x :=
  ⟨leadingInput x h₃,cubicInput x h₃,principalInput x h₃⟩

theorem «exclude» [IsAlgClosed K] (x : RepeatScaled c K) (h₃ : ‖(3:K)‖ < 1)
    (hq : c ≠ 0) : residue x.B = 0 :=
  (analyticInput x h₃).exclude h₃ hq

end Turns.ReversalMixed
