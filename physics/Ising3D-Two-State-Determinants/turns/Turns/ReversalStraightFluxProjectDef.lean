import Turns.ReversalStraightGrowthTaylor

/-! # Projected regular Taylor coefficients of a finite determinant window -/
noncomputable section
namespace Turns.Reversal.Straight.Infinity.Jet

variable {K : Type*} [CommRing K]

def frontCoeff (m : ℕ) (d : Exp) (n : ℕ) (f : Ring K) : K :=
  PowerSeries.coeff (n + needed d f) (Decay.expand (projected (needed d f) m d f))

end Turns.Reversal.Straight.Infinity.Jet
