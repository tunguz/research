import Turns.ReversalPolesBound
import Turns.ReversalPolesObserve
import Turns.ReversalPolesOldRead
import Turns.ReversalPolesSpatialMarked
import Turns.ReversalProjectionFlux

/-! # The change of expansion at the straight pole

At every prescribed new parameter monomial and longitudinal order the
two finite determinant representatives are compared before the active
and inactive spatial observations are applied. This yields equality for
arbitrarily large finite windows. The separate stabilization of the
marked coefficients then gives a simultaneous identity in every order.
-/
noncomputable section
namespace Turns.Reversal.Straight.Infinity.Jet
open Turns.Reversal.Straight.Flux

variable {K : Type*} [NormedField K] [CharZero K]
    {P : Exp → ℕ → K} {x : Point K} {c : ℚ} {y : K} {a : Input x P c y}

/-- The first stabilized logarithm determines the second expansion. -/
theorem Stable.stable (h : Stable a.F) : Infinity.Stable a :=
  h.of_observations (old_close_marked K) old_read marked_read

/-- Explicit finite cutoff for all longitudinal orders at once. -/
theorem Stable.at_degree (h : Stable a.F) (b : Exp) {N t : ℕ}
    (hN : (∑ i, b i) < N) (ht : 3*N ≤ t) : MomentEq a b N t :=
  h.stable.uniform_moments b hN ht

end Turns.Reversal.Straight.Infinity.Jet

