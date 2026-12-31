import Turns.ReversalMixedCandidateCollapse
import Turns.ReversalMixedCandidateShuffle

/-!
# Vanishing of the mixed candidate poles at every total order

This proof includes the power supplied by the implicit moments, the
explicit powers of a₀ and the deformation parameter. Each regrouping is
finite in each total order. The Laurent shift acts as a tail operation,
which preserves polynomiality with no restriction on its size.
-/
noncomputable section
namespace Turns.ReversalMixed.CandidateFactors
open PowerSeries Reversal.ProjectionMoments Reversal.ProjectionMoments.Pole
  Pole.Explicit Projection.Mixed Finset Decay.PoleGroup

variable {R : Type*} [CommRing R] [Algebra ℚ R]
variable (B p q E : R⟦X⟧) (ρ ℓ : R)

theorem regroup (m n : ℕ) :
    (∑ i ∈ antidiagonal n, slice i.1 (nonnegative 1 B (C ρ) (C ℓ) p E q i.2 m)) =
      ∑ v ∈ window n, C (ρ^move v) * tail (move v)
        (∑ i ∈ antidiagonal v.1.1, slice i.1 (piece 1 B (C ρ) (C ℓ) p E q m v.1.2 i.2 v.2)) := by
  ext1 y
  let f (d b r j : ℕ) := ρ^(r+j) *
    coeff d (coeff (y+(r+j)) (piece 1 B (C ρ) (C ℓ) p E q m r b j))
  have hf (d b r j : ℕ) (hj : b < j) : f d b r j = 0 := by
    simp only [f, piece_zero _ _ _ _ _ _ _ _ _ _ _ hj, map_zero, mul_zero]
  simp only [map_sum, slice_coeff, coeff_nonnegative, ← map_pow C, coeff_C_mul,
    coeff_tail, mul_sum]
  exact shuffle f hf n

theorem branch_nonnegative (j : Bool) (k h : R⟦X⟧)
    (hb : Branch j k (C ρ*X) (X*p) (X*q) B) (he : 2*(X*E) = k*(k-1))
    (hh : 2*h = 1) (hk : constantCoeff k = 1)
    (m n : ℕ) (hm : 1 ≤ m) (hm3 : m ≤ 3) :
    Poly (∑ i ∈ antidiagonal n, slice i.1 (nonnegative 1 B (C ρ) (C ℓ) p E q i.2 m)) := by
  rw [regroup]
  refine Pole.Poly.sum _ _ fun v _ => Pole.Poly.mul (Pole.Poly.const _) ?_
  obtain ⟨N,hN⟩ := branch_piece B p q E ρ ℓ j k h hb he hh hk m v.1.1 v.1.2 v.2 hm hm3
  refine ⟨N, fun y hy => ?_⟩
  rw [coeff_tail]
  exact hN _ (by omega)

end Turns.ReversalMixed.CandidateFactors
