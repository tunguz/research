import Turns.ReversalProjectionMomentsCapTensor

/-! # The common factor of the two-axis sector

The outer variable in `front` is Y. Next comes the total explicit
degree, followed by the placeholder for the explicit a₀ powers.
The phase embedding skips the separate moment placeholder.
-/

noncomputable section
namespace Turns.Reversal.ProjectionMoments.Pole.Explicit.Quadratic

open PowerSeries RepeatDegree
variable {R : Type*} [CommRing R]

def front (M B ρ ℓ : R) : R⟦X⟧⟦X⟧⟦X⟧ :=
  1-C (C (C (M-B)))*X*(1+C (C X * X))+C (C (C (ρ*M^2+ℓ))*X)*X

def embed : R⟦X⟧⟦X⟧⟦X⟧ →+* Double (A R) :=
  PowerSeries.map (PowerSeries.map (scalar R⟦X⟧))

def VV (j : Fin 3) : Double (A R) := C (C (V j))

def admissible (P : Double (A R)) : Prop :=
  Poly P ∧ ∀ k, Bound 0 (coeff k (transpose _ P))

end Turns.Reversal.ProjectionMoments.Pole.Explicit.Quadratic
