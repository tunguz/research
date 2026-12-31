import Turns.ReversalProjectionRows
import Turns.ReversalMixedQuadraticDefs

/-! # Replacing explicit powers of a₀ by backwards Y shifts -/

noncomputable section
namespace Turns.Reversal.ProjectionMoments.Pole.Explicit.Quadratic
open PowerSeries RepeatDegree
variable {R : Type*} [CommRing R]

def moved (ρ : R) (P : ℕ → ℕ → R⟦X⟧⟦X⟧) (N : ℕ) : R⟦X⟧ :=
  mk fun y => ∑ i ∈ window N, ρ^move i * coeff i.2 (coeff (y+move i) (P i.1.1 i.1.2))

def MoveCap (P : ℕ → ℕ → R⟦X⟧⟦X⟧) : Prop :=
  ∀ n r y j : ℕ, n < j → coeff j (coeff y (P n r)) = 0

def mulFront (M B ρ ℓ : R) (P : ℕ → ℕ → R⟦X⟧⟦X⟧) (n r : ℕ) : R⟦X⟧⟦X⟧ :=
  coeff n (transpose _ (front M B ρ ℓ) * mk (fun k => P k r))

end Turns.Reversal.ProjectionMoments.Pole.Explicit.Quadratic
