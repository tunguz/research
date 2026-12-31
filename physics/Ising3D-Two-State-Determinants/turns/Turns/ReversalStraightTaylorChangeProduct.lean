import Turns.ReversalStraightTaylorChangeAxis
import Turns.ReversalStraightTaylorFlatten

/-!
# The product over three axes after inactive substitution

Each active axis contributes its original monomial. Each inactive
axis contributes one term for every pair of exponents in the support
of its bivariate window. Summing over independent choices gives the
coefficient and exponent of each term before collecting like terms.
-/

noncomputable section
namespace Turns.Reversal.Straight.Infinity.Jet.Change
open Finset MvPolynomial
open scoped LaurentPolynomial

def part (m : ℕ) (u : Index) (j : Fin 3) (q : Pair) : Index :=
  if j.val < m then flatActive u j else flatIndex j q

def total (m : ℕ) (u : Index) (q : Pairs) : Index :=
  flatBase u + ∑ j, part m u j (q j)

variable (K : Type*) [CommRing K]

private theorem expand_flatAxis (m N : ℕ) (u : Index) (j : Fin 3) :
    flatAxis K m N u j = ∑ q ∈ choices K m N u j,
      monomial (part m u j q) (LaurentPolynomial.C (factor K m N u j q)) := by
  by_cases hj : j.val < m
  · rw [flatAxis_active K m N u j hj]
    simp only [choices, factor, part, ite_eq_left hj, sum_singleton, map_one]
  · simp only [flatAxis, choices, factor, part, ite_eq_right hj]
    simpa only [map_sum, inactiveEval_monomial] using
      congrArg (inactiveEval K j) (MvPolynomial.as_sum (inactivePoly K (u (vi j)) (u (zi j)) N))

theorem expand_inactiveSub (m N : ℕ) (u : Index) (a : K[T;T⁻¹])
    (hu : ∀ j, u (wi j) = 0) :
    inactiveSub K m N (monomial u a) =
      ∑ q ∈ Fintype.piFinset (choices K m N u), monomial (total m u q)
        (LaurentPolynomial.C (∏ j, factor K m N u j (q j)) * a) := by
  rw [inactiveSub_monomial K m N u a hu]
  simp only [expand_flatAxis]
  rw [prod_univ_sum, mul_sum]
  refine sum_congr rfl fun q _ => ?_
  rw [map_prod]
  simp only [total, Fin.prod_univ_three, Fin.sum_univ_three, monomial_mul_monomial]
  rw [mul_comm a]

end Turns.Reversal.Straight.Infinity.Jet.Change
