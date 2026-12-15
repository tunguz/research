import EvansCodazziData
import EvansConstraints

/-! Identify all the rational constraint rows with the original matching
matrix at the physical radius y = 1. No hypothesis on frequency is used. -/
set_option autoImplicit false
set_option maxHeartbeats 20000000
set_option maxRecDepth 16384
noncomputable section
namespace PC3461.Evans.Symbol

def constraintMatrix (y u : ℝ) : Matrix (Fin 5) (Fin 20) ℝ :=
  Matrix.of fun i j => (codazzi i j).val y u

theorem codazzi_at_one (u : ℝ) : constraintMatrix 1 u = Junction.fullConstraints u := by
  ext i j
  induction j using Fin.addCases (m := 10) (n := 10) with
  | left j =>
    rw [Junction.fullConstraints, Matrix.of_apply, Fin.append_left]
    fin_cases i <;> fin_cases j <;>
      norm_num [constraintMatrix, codazzi, Fraction.zero, Fraction.val, Fraction.param,
        Fin.castAdd, Fin.castLE, Junction.constraintValues] <;> ring
  | right j =>
    rw [Junction.fullConstraints, Matrix.of_apply, Fin.append_right]
    fin_cases i <;> fin_cases j <;>
      norm_num [constraintMatrix, codazzi, Fraction.zero, Fraction.val, Fraction.param,
        Fin.natAdd, Junction.constraints] <;> ring

#print axioms codazzi_at_one
end PC3461.Evans.Symbol
