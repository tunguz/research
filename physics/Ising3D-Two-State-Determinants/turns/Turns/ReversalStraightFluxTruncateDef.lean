import Turns.ReversalStraightGrowthRows

/-! # Truncations of the logarithm in a determinant window -/
noncomputable section
namespace Turns.Reversal.Straight.Infinity.Jet
open Finset

variable {K : Type*} [CommRing K] [Algebra ℚ K]

/-- The truncation index here is independent of the depth of any
geometric polynomial already used to construct `f`. -/
def partialLog (N : ℕ) (f : Ring K) : Ring K :=
  ∑ j ∈ range N, MvPolynomial.C (LaurentPolynomial.C (algebraMap ℚ K (-1 / (j+1:ℚ)))) *
    (1 - f)^(j+1)

theorem logarithm_eq_partialLog (m N : ℕ) :
    logarithm K m N = partialLog N (adjusted K m N) := rfl

end Turns.Reversal.Straight.Infinity.Jet
