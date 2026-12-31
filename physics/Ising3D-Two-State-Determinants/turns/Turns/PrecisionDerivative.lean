import Turns.LogDet
import Turns.Walk
import Mathlib.Tactic.Ring

/-!
# Removal of straight ray factors over an arbitrary commutative ring

The constant Laurent coefficient of the logarithmic derivative of each
straight product vanishes to every order. The proof uses a diagonal
matrix and Jacobi's formula before reducing in the coefficient ring.
It works in residue characteristic three and in rings with nilpotents.
-/

noncomputable section
namespace Turns.Precision
open Walk PowerSeries

variable {ι R : Type*} [Fintype ι] [CommRing R]

def straight (w : ι → R) (s : ι → Ray) : (Laurent R)⟦X⟧ :=
  ∏ i, (1 - X * C (AddMonoidAlgebra.single (step (s i)) (w i) : Laurent R))

@[simp] theorem straight_cc (w : ι → R) (s : ι → Ray) :
    constantCoeff (straight w s) = 1 := by
  simp [straight]

theorem straight_zero (w : ι → R) (s : ι → Ray) (n : ℕ) :
    (coeff n (derivative (straight w s) * invOfUnit (straight w s) 1)).coeff 0 = 0 := by
  classical
  let f (i : ι) : Laurent R := AddMonoidAlgebra.single (step (s i)) (w i)
  have e : straight w s = LogDet.detSeries (Matrix.diagonal f) := by
    rw [straight, LogDet.detSeries, ← Matrix.det_diagonal]
    congr 1
    ext i j : 1
    by_cases h : i = j
    · subst j; simp [f]
    · simp [h]
  rw [e, LogDet.coeff_logDerivative, Matrix.diagonal_pow, Matrix.trace_diagonal,
    AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply, AddMonoidAlgebra.coeff_sum,
    Finset.sum_apply', neg_eq_zero]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hstep : step (s i) ≠ 0 := by
    intro h
    have he := congrFun h (s i).1
    cases hs : (s i).2 <;> simp [step, hs] at he
  have h : (n+1) • step (s i) ≠ 0 := by rw [Ne, nsmul_eq_zero_iff]; simp [hstep]
  simp only [Pi.pow_apply, f, AddMonoidAlgebra.single_pow, AddMonoidAlgebra.coeff_single,
    Finsupp.single_apply, ite_eq_right h]

theorem derivative_mul {A : Type*} [CommRing A] (P Q : A⟦X⟧)
    (hP : constantCoeff P = 1) (hQ : constantCoeff Q = 1) :
    derivative (P * Q) * invOfUnit (P * Q) 1 =
      derivative P * invOfUnit P 1 + derivative Q * invOfUnit Q 1 := by
  have hPQ : constantCoeff (P * Q) = (1 : Aˣ) := by simp [hP, hQ]
  have hu := (isUnit_iff_constantCoeff.mpr (show IsUnit (constantCoeff (P*Q)) from
    hPQ.symm ▸ (1 : Aˣ).isUnit))
  apply hu.mul_left_inj.mp
  rw [mul_assoc, invOfUnit_mul _ _ hPQ, mul_one, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  calc
    _ = derivative Q * (invOfUnit Q 1 * Q) * P + derivative P * (invOfUnit P 1 * P) * Q := by
      rw [invOfUnit_mul Q 1 hQ, invOfUnit_mul P 1 hP]
      ring
    _ = _ := by ring

theorem straight_mul (w : ι → R) (s : ι → Ray) (P : (Laurent R)⟦X⟧)
    (hP : constantCoeff P = 1) (n : ℕ) :
    (coeff n (derivative (straight w s * P) * invOfUnit (straight w s * P) 1)).coeff 0 =
      (coeff n (derivative P * invOfUnit P 1)).coeff 0 := by
  rw [derivative_mul _ _ (straight_cc _ _) hP, map_add, AddMonoidAlgebra.coeff_add,
    Finsupp.add_apply, straight_zero, zero_add]

end Turns.Precision
