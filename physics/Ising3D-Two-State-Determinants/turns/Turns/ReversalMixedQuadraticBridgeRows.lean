import Turns.ReversalMixedQuadraticShiftDefs

/-!
# The quadratic two-axis rows before and after a₀ = ρ/Y

The independent η marker selects degree two in p, E and q before
the sum over phase moments. This sum is finite at each total degree
even when no bound on the final Y coefficient has been imposed.
-/
noncomputable section
namespace Turns.Reversal.ProjectionMoments.Pole.Explicit.Quadratic
open PowerSeries RepeatDegree
open Turns.Projection.Mixed (slice slice_coeff)

variable {R : Type*} [CommRing R] [Algebra ℚ R] (M B ρ ℓ p E q : R)

def pairRows (n r : ℕ) : R⟦X⟧⟦X⟧ :=
  mk fun y => mk fun j => coeff y (slice 2
    (piece (C M) (C B) (C ρ) (C ℓ) (X*C p) (X*C E) (X*C q) 2 r n j))

theorem pairRows_cap : MoveCap (pairRows M B ρ ℓ p E q) := by
  intro n r y j hj
  rw [pairRows, coeff_mk, coeff_mk, piece_zero _ _ _ _ _ _ _ _ _ _ _ hj,
    slice_coeff, map_zero, map_zero]

theorem pairRows_moved (N : ℕ) :
    slice 2 (nonnegative (C M) (C B) (C ρ) (C ℓ) (X*C p) (X*C E) (X*C q) N 2) =
      moved ρ (pairRows M B ρ ℓ p E q) N := by
  ext1 y
  rw [slice_coeff, coeff_nonnegative, map_sum, moved, coeff_mk]
  apply Finset.sum_congr rfl
  intro i _
  rw [pairRows, coeff_mk, coeff_mk, slice_coeff, ← map_pow, coeff_C_mul]

end Turns.Reversal.ProjectionMoments.Pole.Explicit.Quadratic

