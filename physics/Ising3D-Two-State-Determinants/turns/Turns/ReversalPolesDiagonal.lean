import Turns.ReversalProjectionMomentsTensor

/-!
# Diagonal of the two-variable universal logarithm

Here a is the reciprocal squared bridge length. In the old perturbation
degree m the coefficient of the logarithm is multiplied by a^m. This makes
every phase coefficient polynomial in a. We only use finite diagonals.
-/
noncomputable section
namespace Turns.ReversalMixed.Universal
open Turns.Reversal.ProjectionMoments PowerSeries
open scoped Polynomial

variable {K : Type*} [CommRing K]

def part (ρ : K) (y d : ℕ) (F : Phases K[X][X]) : Phases K[X] :=
  F.coeff.sum fun e c => AddMonoidAlgebra.single e
    (Polynomial.C (ρ^y) * Polynomial.X^d * (c.coeff d))

def diagonal (ρ : K) (m : ℕ) (H : PowerSeries (Phases K[X][X])) : Phases K[X] :=
  ∑ y ∈ Finset.range (m+1), part ρ y (m-y) (coeff y H)

def signedCT (F : Phases K[X]) : K⟦X⟧ :=
  let s := fun j => omegaSeries K j + 2 * xi K j
  F.coeff.sum fun e c => (c : K⟦X⟧) * s e.1 * s e.2.1 * s e.2.2

end Turns.ReversalMixed.Universal
