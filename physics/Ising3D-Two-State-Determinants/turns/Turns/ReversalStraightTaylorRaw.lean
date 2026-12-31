import Turns.ReversalStraightFluxRaw

/-! # Finite logarithm before straight normalization -/

noncomputable section
namespace Turns.Reversal.Straight.Infinity.Jet

/-- The same finite logarithm as in the normalized windows, applied to the raw determinant. -/
def rawLog (K : Type*) [CommRing K] [Algebra ℚ K] (m N : ℕ) : Ring K :=
  ∑ j ∈ Finset.range N, MvPolynomial.C (LaurentPolynomial.C (algebraMap ℚ K (-1 / (j+1:ℚ)))) *
    (1 - raw K m N)^(j+1)

end Turns.Reversal.Straight.Infinity.Jet
