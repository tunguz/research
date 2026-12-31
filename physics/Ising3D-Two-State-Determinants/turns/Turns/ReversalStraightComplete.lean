import Turns.ReversalStraightStability
import Turns.ReversalTriple
import Turns.ReversalPolesStable

/-!
# The straight case of the second boundary at three

The two stability theorems compare formal projected logarithm
coefficients before evaluating the parameters. For each parameter
monomial the thermal coefficients stabilize together. The cutoffs may
depend on the monomial. In the passage to the initial forms, a single
cutoff is needed only on a finite set of monomials.
-/

namespace Turns.Reversal.Straight

open Poles Infinity

theorem Taylor.identities (K : Type*) [NormedField K] [CharZero K] : Taylor.Identities K :=
  Taylor.of_second (fun _ h => h.stable)

theorem expanded {K : Type*} [NormedField K] [CharZero K] [IsUltrametricDist K]
    [IsAlgClosed K] [CompleteSpace K] {Q : ℚ} (h₃ : ‖(3:K)‖ < 1) (hc : Q ≠ 0)
    (x : RepeatScaled Q K) (hb : residue x.B = 0) : ExpandedInput x :=
  (Taylor.identities K).expanded h₃ hc hb

/-- Exclusion at the straight branch of the repeated-root pole.
The nonzero-direction condition is itself a consequence of the trace
identity. No expansion data are supplied by the caller. -/
theorem excluded {K : Type*} [NormedField K] [CharZero K] [IsUltrametricDist K]
    [IsAlgClosed K] [CompleteSpace K] {Q : ℚ} (h₃ : ‖(3:K)‖ < 1) (hc : Q ≠ 0)
    (x : RepeatScaled Q K) (hb : residue x.B = 0) : False :=
  chart_exclusion x h₃ hb (x.pEq_ne hc) ((expanded h₃ hc x hb).chart h₃ hc hb)

end Turns.Reversal.Straight

