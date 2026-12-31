import Turns.ReversalStraightGrowthTensor

/-! # Total cost of parameters and signed phase powers -/
noncomputable section
namespace Turns.Reversal.Straight.Infinity.Jet

def cost (m : ℕ) (u : Index) : ℤ :=
  4*((u 0:ℤ)+u 1+u 2+u 3+u 4+u 5) +
    ∑ j : Fin 3, if j.val < m then ((u (vi j):ℤ) - u (zi j)) else (u (wi j):ℤ)

def High {K : Type*} [CommRing K] (m : ℕ) (N : ℤ) (f : Ring K) : Prop :=
  ∀ u, cost m u < N → f.coeff u = 0

end Turns.Reversal.Straight.Infinity.Jet
