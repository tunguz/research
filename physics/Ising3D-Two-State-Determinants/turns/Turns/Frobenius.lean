import Turns.Walk
import Mathlib.LinearAlgebra.Matrix.CharP
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Frobenius for walk moments

The characteristic polynomial of a matrix raised to the characteristic is obtained
by applying Frobenius to each coefficient. The lattice is torsion-free, so only the
original constant term contributes to the constant term of a Laurent polynomial's power.
-/

namespace Turns.Walk

open Polynomial Matrix

variable {R : Type*} [CommRing R]

/-- Frobenius acts coefficientwise on the characteristic polynomial of a matrix power. -/
theorem charpoly_pow_prime {ι : Type*} [DecidableEq ι] [Fintype ι] [Nonempty ι]
    (M : Matrix ι ι R) (p : ℕ) [hp : Fact p.Prime] [CharP R p] :
    (M ^ p).charpoly = M.charpoly.map (frobenius R p) := by
  apply expand_injective hp.out.pos
  rw [← map_expand, map_frobenius_expand]
  unfold charpoly
  rw [AlgHom.map_det, ← coe_detMonoidHom,
    ← (detMonoidHom : Matrix ι ι R[X] →* R[X]).map_pow]
  apply congr_arg det
  apply matPolyEquiv.injective
  rw [map_pow, matPolyEquiv_charmatrix, sub_pow_char_of_commute p (C M).commute_X, ← C_pow]
  exact matPolyEquiv_eq_X_pow_sub_C p M

/-- The trace identity holds over every commutative ring of prime characteristic. -/
theorem trace_pow_prime {ι : Type*} [DecidableEq ι] [Fintype ι] [Nonempty ι]
    (M : Matrix ι ι R) (p : ℕ) [Fact p.Prime] [CharP R p] :
    (M ^ p).trace = M.trace ^ p := by
  rw [trace_eq_neg_charpoly_coeff, trace_eq_neg_charpoly_coeff, charpoly_pow_prime,
    coeff_map, ← map_neg, frobenius_def]

open AddMonoidAlgebra

private theorem laurent_charP (R : Type*) [CommRing R] (p : ℕ) [CharP R p] :
    CharP (Laurent R) p where
  cast_eq_zero_iff n := by rw [natCast_def, single_eq_zero, CharP.cast_eq_zero_iff R p]

/-- In characteristic p, each exponent d is sent to p • d, which vanishes only for d = 0. -/
theorem coeff_zero_pow_prime (f : Laurent R) (p : ℕ) [hp : Fact p.Prime] [CharP R p] :
    (f ^ p).coeff 0 = f.coeff 0 ^ p := by
  let := laurent_charP R p
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp [hp.out.ne_zero]
  | add f g hf hg =>
    simp only [add_pow_char, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hf, hg]
  | single d r =>
    simp only [single_pow, coeff_single, Finsupp.single_apply,
      nsmul_eq_zero_iff_right hp.out.ne_zero]
    split <;> simp [hp.out.ne_zero]

/-- Multiplying the walk length by the characteristic raises the moment to that power. -/
theorem moment_mul_prime (T : Blocks R) (n p : ℕ) [Fact p.Prime] [CharP R p] :
    moment T (n * p) = moment T n ^ p := by
  let := laurent_charP R p
  rw [moment, pow_mul, trace_pow_prime, coeff_zero_pow_prime, moment]

end Turns.Walk
