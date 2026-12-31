import Turns.ReversalProjectionLeadingFamily
import Turns.ReversalProjectionMomentsSigned
import Mathlib.RingTheory.Localization.FractionRing

/-! # From a scalar graded trace identity to its power-series specialization -/
noncomputable section
namespace Turns.ReversalMixed.Raw
open PowerSeries Reversal.ProjectionMoments.Pole

def ScalarLaw (L : Type*) [Field L] [CharZero L] : Prop :=
  ∀ M B ρ ℓ p E q : L, ρ ≠ 0 → ∀ n N : ℕ, 0 < n →
    (n:L) * coeff n (Explicit.full M B ρ ℓ p E q N) =
      -6 * coeff N (MvPolynomial.eval₂Hom PowerSeries.C
        ![PowerSeries.X, X*C ρ, X*C ℓ] (column ((2:L)⁻¹) M B p E q n))

end Turns.ReversalMixed.Raw
