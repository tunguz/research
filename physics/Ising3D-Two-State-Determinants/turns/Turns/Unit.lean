import Turns.UnitLog
import Turns.UnitBlocksBinary
import Turns.UnitDeriv
import Turns.UnitProduct
import Turns.UnitReindex
import Turns.UnitSeed

/-!
# Integral unit and Jacobian for independent turns

The polynomials `F n` are successive coefficients in degrees `4,6,…,2n+2`.
The derivative of each logarithmic coefficient counts walks with a specified
transition removed. The passage to the unit is triangular in these degrees.
-/

noncomputable section

namespace Turns.Unit

open Walk MvPolynomial

/-- The derivative of the logarithmic series, before reduction modulo two. -/
def logPartial (j : Fin 96) : ℕ → Poly
  | 0 => 0
  | k+1 => -((symbol T ^ k) (b j) (a j)).coeff (-step (a j).1)

theorem pderiv_neg_moment (j : Fin 96) (n : ℕ) :
    pderiv j (-moment T (n+1)) = ((n+1 : ℕ) : Poly) * logPartial j (n+1) := by
  rw [map_neg, pderiv_moment T j (a j) (b j) (pderiv_T j), logPartial,
    Nat.cast_succ, mul_neg]

theorem logPartial_two (j : Fin 96) : logPartial j 2 = 0 := by
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero 1) : (↑(1+1 : ℕ) : Poly) ≠ 0)
  rw [← pderiv_neg_moment j 1, moment_T_two, neg_zero, map_zero, mul_zero]

theorem pderiv_F {n : ℕ} (i : Fin n) (j : Fin 96) :
    pderiv j (F n i) =
      ∑ k : Fin n, (if k ≤ i then unit (2 * (i.val - k.val)) else 0) *
        logPartial j (2 * k.val + 4) := by
  exact (pderiv_unit j unit (fun k => -moment T k) (logPartial j)
    unit_zero unit_rec (pderiv_neg_moment j) (2 * i.val + 3)).trans
      (even_convolution i unit (logPartial j) unit_odd (logPartial_two j))

theorem aeval_logPartial (block : ℕ → ℕ) (i : ℕ) (j : Fin 96) :
    aeval (Lift.seed block) (logPartial j (2*i+4)) = Binary.entry block i j := by
  have hn (x : ZMod 2) : -x = x := by decide +revert
  rw [logPartial, map_neg, hn, entry_eq, walks_eq, map_walks, aeval_T, walks_eq]

/-- The binary Jacobian is the unit lower triangular convolution of the
Laurent entries of the derivative matrix. -/
theorem jacobianIdentity {n : ℕ} (e : Fin n → Fin 96) (block : ℕ → ℕ) :
    Lift.JacobianIdentity (F n) e block (fun i => aeval (Lift.seed block) (unit i)) := by
  intro i j
  rw [pderiv_F, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, aeval_logPartial]
  split <;> simp

end Turns.Unit
