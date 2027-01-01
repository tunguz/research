import DefEnergy
import DefCone

/-! Each field and each bond is a nonnegative combination of generator monomials. -/
noncomputable section
namespace Ising3D.Per
open ConstructiveQFT.Model.Ising3D.ScalingLimit

theorem qSum_good (V : Type) [Fintype V] [DecidableEq V] (i : Fin 4) :
    Good (gen (V := V)) (qSum i) := by
  unfold qSum
  refine Good.sum fun x => ?_
  exact (Good.const gen (by norm_num : (0 : ℝ) ≤ 2)).mul (Good.gen gen (x, i))

theorem qEnergy_good {V : Type} [Fintype V] [DecidableEq V]
    (f : V → Fin 3 → V) (w : V → Fin 3 → Bool) :
    Good gen (qEnergy f w) := by
  unfold qEnergy
  refine Good.mul (Good.const gen criticalBeta_nonneg) ?_
  refine Good.sum fun x => Good.sum fun i => ?_
  have term (a b : Fin 4) := (Good.gen gen (x, a)).mul (Good.gen gen (f x i, b))
  refine Good.add ((term 0 0).add (term 1 1)) ?_
  cases w x i
  · exact (term 2 2).add (term 3 3)
  · exact (term 2 3).add (term 3 2)

end Ising3D.Per
