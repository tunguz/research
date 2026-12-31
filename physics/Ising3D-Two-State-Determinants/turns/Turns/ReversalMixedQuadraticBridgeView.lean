import Turns.ReversalMixedQuadraticView

/-!
# Only the complementary factor can remain after the Laurent shifts

Removing the lower Laurent coefficients and taking a coefficient in
each of the three markers preserve the localization at the same factor.
-/
noncomputable section
namespace Turns.Reversal.ProjectionMoments.Pole.Explicit.Quadratic
open PowerSeries Decay Turns.Projection.Mixed
open Decay.PoleGroup (tail coeff_tail)

variable {R : Type*} [CommRing R]

private theorem slice_factor {c : R} {f : R⟦X⟧⟦X⟧}
    (h : Localized (Decay.PoleGroup.factor (C c)) f) (j : ℕ) :
    Localized (Decay.PoleGroup.factor c) (slice j f) := by
  obtain ⟨a,ha⟩ := h
  refine ⟨a,slice_regular ?_ j⟩
  simpa only [Polynomial.map_pow, Decay.PoleGroup.factor, Polynomial.map_sub,
    Polynomial.map_one, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X] using ha

theorem moved_local {c ρ : R} {P : ℕ → ℕ → R⟦X⟧⟦X⟧}
    (hP : ∀ n r, Localized (Decay.PoleGroup.factor (C c)) (P n r)) (N : ℕ) :
    Localized (Decay.PoleGroup.factor c) (moved ρ P N) := by
  have hm : moved ρ P N = ∑ i ∈ window N,
      C (ρ^move i) * tail (move i) (slice i.2 (P i.1.1 i.1.2)) := by
    ext1 y
    rw [moved, coeff_mk, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [coeff_C_mul, coeff_tail, slice_coeff]
  rw [hm]
  apply Localized.sum
  intro i _
  apply Localized.mul _ ((slice_factor (hP _ _) _).tail _)
  rw [← Polynomial.coe_C]
  exact Localized.polynomial _

theorem view_local {M : R} {P : ℕ → ℕ → R⟦X⟧⟦X⟧⟦X⟧⟦X⟧}
    (h : ∀ n r, Localized (Decay.PoleGroup.factor (C (C (C M)))) (P n r)) (j k : ℕ) :
    Localized (Decay.PoleGroup.factor M) (view P j k) :=
  slice_factor (slice_factor (moved_local h _) _) _

end Turns.Reversal.ProjectionMoments.Pole.Explicit.Quadratic

