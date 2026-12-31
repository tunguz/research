import Turns.ReversalStraightFluxTruncateDef
import Turns.ReversalStraightFluxTall
import Turns.ReversalStraightFluxLog

/-!
# Logarithms in the filtration by signed phase and Taylor degree

Both truncations and products have finite error bounds. Thus the
coefficient comparison will not require the logarithm of a Laurent series.
-/
noncomputable section
namespace Turns.Reversal.Straight.Infinity.Jet
open Finset

variable {K : Type*} [CommRing K] [Algebra ℚ K]

theorem partialLog_eq_shortLog (N : ℕ) (f : Ring K) :
    partialLog N f = shortLog N f := rfl

theorem Tall.partialLog_mul (m N : ℕ) {f g : Ring K}
    (hf : Tall m 1 (1-f)) (hg : Tall m 1 (1-g)) :
    Tall m N (partialLog N (f*g) - (partialLog N f + partialLog N g)) := by
  let I : AddSubgroup (Ring K) := {
    carrier := {p | Tall m N p}
    zero_mem' := Tall.zero
    add_mem' := fun h k => Tall.add h k
    neg_mem' := fun h => Tall.neg h }
  refine shortLog_mul_mem N f g I fun t a b hab => ?_
  rw [MvPolynomial.algebraMap_apply]
  exact (((Tall.c _).mul (hf.pow a)).mul (hg.pow b)).mono (by omega)

theorem Tall.partialLog_sub (m N L : ℕ) {f : Ring K}
    (hf : Tall m 1 (1-f)) (hl : N ≤ L) :
    Tall m N (partialLog N f - partialLog L f) := by
  have hs := sum_range_add_sum_Ico (fun j =>
    MvPolynomial.C (LaurentPolynomial.C (algebraMap ℚ K (-1 / (j+1:ℚ)))) *
      (1-f)^(j+1)) hl
  rw [partialLog, partialLog, ← hs, sub_add_cancel_left]
  refine Tall.neg (Tall.sum _ _ fun j hj => ?_)
  have := (mem_Ico.mp hj).1
  exact ((Tall.c _).mul (hf.pow (j+1))).mono (by omega)

end Turns.Reversal.Straight.Infinity.Jet
