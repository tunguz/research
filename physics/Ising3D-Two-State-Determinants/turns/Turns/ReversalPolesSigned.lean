import Turns.ReversalPolesSignedComponent
import Turns.ReversalPolesUniversalFull

/-!
# The signed moment on one finite diagonal

The coefficient of reciprocal degree N on diagonal n+N recovers
the coefficient of Y^n in the total explicit and implicit degree N.
All sums are finite. In particular the proof applies at n=0, at N=0,
and without dividing by ρ.
-/

noncomputable section
namespace Turns.ReversalMixed.Universal
open Turns.Reversal.ProjectionMoments Pole PowerSeries Finset

variable {K : Type*} [CommRing K] [Algebra ℚ K]

theorem signed_coeff (M B ρ ℓ p E q : K) (n N : ℕ) :
    coeff N (signedCT (diagonal ρ (n+N) (H M B ρ ℓ p E q))) =
      ρ^n * coeff n (Explicit.full M B ρ ℓ p E q N) := by
  rw [Signed.diagonal_coeff,Signed.coeff_full,mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [Explicit.fullPiece,coeff_mk,pow_add,mul_assoc]
  rw [Signed.graded_component _ _ _ _ _ ((Explicit.index_iff N i).mp hi).2
    (graded_full M B ρ ℓ p E q _ _)]

end Turns.ReversalMixed.Universal
