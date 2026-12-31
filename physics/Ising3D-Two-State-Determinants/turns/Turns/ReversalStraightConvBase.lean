import Turns.ReversalStraightFace

/-!
# Finite parameter convolution for the Laurent rows

Each multi-index admits finitely many decompositions. The convolution
therefore takes place before any evaluation of the parameter series.
-/
noncomputable section
namespace Turns.Reversal.Straight.Infinity
open Finset PowerSeries
open scoped LaurentPolynomial

def expPairs (d : Exp) : Finset (Exp × Exp) :=
  ((Iic d) ×ˢ (Iic d)).filter fun ab => d = ab.1 + ab.2

@[simp] theorem mem_expPairs {d : Exp} {ab : Exp × Exp} :
    ab ∈ expPairs d ↔ d = ab.1 + ab.2 := by
  simp only [expPairs, mem_filter, mem_product, mem_Iic, and_iff_right_iff_imp]
  rintro rfl
  constructor <;> intro i <;> simp [Pi.add_apply]

variable {K : Type*} [NormedField K]

structure Conv (u : K) (Z F : Exp → K[T;T⁻¹]) : Prop where
  nz : u ≠ 0
  origin : F 0 = 0
  relation : ∀ d, C u * (X * derivative (Decay.expand (Z d))) =
    6 * ∑ ab ∈ expPairs d, Decay.expand (Z ab.1) * Decay.expand (F ab.2)

end Turns.Reversal.Straight.Infinity
