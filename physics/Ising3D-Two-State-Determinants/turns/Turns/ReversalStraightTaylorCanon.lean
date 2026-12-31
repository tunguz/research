import Turns.ReversalStraightGrowthRows
import Turns.ReversalStraightTaylorPick

/-! # The canonical signed-axis coefficient before inactive substitution -/
noncomputable section
namespace Turns.Reversal.Straight.Infinity.Jet
open scoped LaurentPolynomial

variable {K : Type*} [CommRing K]

def canon (m : ℕ) (d : Exp) (n : ℕ) (u : Index) (a : K[T;T⁻¹]) : K :=
   ∑ r ∈ window d, if index u r = d then
     (∏ j, (ProjectionMoments.Pole.weight m j ((u (vi j):ℤ) - u (zi j)) (r j) : K)) *
      PowerSeries.coeff (n+u 6+∑ j, r j) (Decay.expand a) else 0

def amount (u : Index) := u 0 + u 1 + u 2 + u 4 + u 5

def phaseIndex (u : Index) : ProjectionMoments.Exponents :=
  let e (j : Fin 3) := ((u (vi j):ℤ) - u (zi j))
  (e 0, e 1, e 2)

def paramIndex (u : Index) : Taylor.Mon :=
  Finsupp.equivFunOnFinite.symm ![u 0,u 1,u 2,u 3,u 4,0]

end Turns.Reversal.Straight.Infinity.Jet
