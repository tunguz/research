import Turns.ReversalMixedMatch

/-!
# A candidate branch parametrized by a small argument

All three weights are divided by a common scale. The resulting parameters
are integral and the fixed candidate is recovered by evaluation.
-/
noncomputable section
namespace Turns.ReversalMixed.Match
open Reversal.Poles PowerSeries

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

structure Lift (j : Bool) (E r l B P Q : integers K) where
  t : integers K
  E' : integers K
  r' : integers K
  l' : integers K
  ev : PowerSeries (integers K) →+* integers K
  Bb : PowerSeries (integers K)
  Pp : PowerSeries (integers K)
  Qq : PowerSeries (integers K)
  k : PowerSeries (integers K)
  h : PowerSeries (integers K)
  ht : ‖(t : K)‖ < 1
  hE : E = t * E'
  hr : r = t * r'
  hl : l = t * l'
  hB : ev Bb = B
  hP : ev Pp = P
  hQ : ev Qq = Q
  hC : ∀ a, ev (C a) = a
  hEv : ∀ f, HasSum (fun n => (integers K).subtype (t^n * coeff n f))
    ((integers K).subtype (ev f))
  hb : Branch j k (C r'*X) (X*(C E'*Pp)) (X*(C E'*Qq)) Bb
  he : 2*(X*C E') = k*(k-1)
  hh : 2*h = 1
  hk : constantCoeff k = 1

end Turns.ReversalMixed.Match
