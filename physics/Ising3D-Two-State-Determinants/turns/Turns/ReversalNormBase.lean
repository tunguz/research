import Turns.EulerCyclic

/-!
# Four coefficients distinguishing the seven isolated points

The order of the rows agrees with the normalized chart at r = 1 in the
reversal manuscript. Repetitions are intentional.
-/
namespace Turns.ReversalNorm
open PowerSeries
noncomputable section

def normRow (j : Fin 7) : Fin 4 → ℕ :=
  ![![2,2,1,1], ![2,2,1,1], ![2,2,1,1], ![1,0,2,2],
    ![0,0,1,2], ![0,2,0,0], ![1,0,0,2]] j

/-- Only four nonconstant coefficients in addition to the initial zeros
are needed. No assumption on other coefficients up to degree 72. -/
def IsolatedNorm {F : Type*} [CommRing F] (j : Fin 7) (N : PowerSeries F) : Prop :=
  (∀ n : ℕ, 0 < n → n ≤ 6 → coeff n N = 0) ∧
  ∀ k : Fin 4, coeff (18 * (k.val + 1)) N = (normRow j k : F)

end
end Turns.ReversalNorm
