import Turns.ReversalMixedThird
import Turns.ReversalMixedQuadratic
import Turns.ReversalMixedCubicIntegral
import Turns.ReversalMixedAxisThirdRows
import Turns.ReversalPolesScalar

/-!
# Closing the common-pole comparison from the literal walk sums
-/
noncomputable section
namespace Turns.ReversalMixed
open Reversal.Poles

variable {K : Type*} [NormedField K] [CharZero K] [IsUltrametricDist K] [CompleteSpace K]
  {c : ℚ}

theorem cubicInput (x : RepeatScaled c K) (h₃ : ‖(3:K)‖ < 1) : CubicInput x := by
  intro hb hc hp e t he hq _
  have hz : residue (p x) = 0 := by rw [p,map_sub,x.d_eq,sub_self]
  obtain ⟨D⟩ := leadingInput x h₃ hb (p x) 1 e t hp hz (mul_one _).symm he hq
    (.inl (by rw [map_one]; exact one_ne_zero))
  refine ⟨D,quadratic h₃ hb hc D,?_,?_⟩
  · rw [D.actual]
    exact Projection.Mixed.row_three_integral x.M x.B 1 e t
  · rw [D.actual,face]
    simpa using Third.row_formula (x.M:K) (x.B:K) (e:K) (t:K)

end Turns.ReversalMixed
