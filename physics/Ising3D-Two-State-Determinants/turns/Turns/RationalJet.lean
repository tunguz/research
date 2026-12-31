import Turns.RationalFinite
import Turns.WalkSpinCutoff

/-!
# Finite agreement in arbitrary restricted families

The cutoff for independent blocks applies before imposing any restriction
on the parameters. Consequently the same cutoff works for every family,
even if the admissibility predicate is not algebraic.
-/

namespace Turns.Rational

open Walk

/-- A single finite jet suffices for the exact log determinant identity
and restricts its multiplier to finitely many rationals. -/
theorem finite_jet :
    ∃ (N : ℕ) (s : Finset ℚ), ∀ (μ : ℂ) (T : Blocks ℂ), Through N μ T →
      IsingIdentity μ T ∧ ∃ q ∈ s, algebraMap ℚ ℂ q = μ := by
  obtain ⟨N, s, h⟩ := finite_candidates.{0}
  refine ⟨N, s, fun μ T hT => ?_⟩
  rw [identity_iff]
  apply h
  intro n hn
  rw [map_mul, map_add, map_natCast, map_one, ← Nat.cast_succ]
  exact hT (n + 1) (Nat.succ_pos n) hn

/-- The parameters on the left may depend on the cutoff. A single
admissible parameter on the right works at all orders. -/
theorem family_identity_iff {ι : Type*} (P : ι → Prop) (μ : ι → ℂ) (T : ι → Blocks ℂ) :
    (∀ N : ℕ, ∃ x, P x ∧ Through N (μ x) (T x)) ↔
      ∃ x, P x ∧ IsingIdentity (μ x) (T x) := by
  constructor
  · intro h
    obtain ⟨N, _, hN⟩ := finite_jet
    obtain ⟨x, hx, hT⟩ := h N
    exact ⟨x, hx, (hN _ _ hT).1⟩
  · rintro ⟨x, hx, hT⟩ N
    exact ⟨x, hx, (through_iff _ _ _).mpr fun k _ => congrArg (PowerSeries.coeff k) hT⟩

end Turns.Rational
