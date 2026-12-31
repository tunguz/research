import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.RingTheory.PowerSeries.Log

/-! # Formal logarithms of determinants

For a matrix `M` over an arbitrary commutative ring the logarithmic derivative of
`det(I - X M)` has coefficient `-trace(M^(n+1))` in degree `n`. The proof applies the
product rule to the columns and verifies the resolvent identity coefficient by
coefficient. No spectrum, convergence assumption or division is needed.

Over a rational algebra the result gives the coefficients of Mathlib's formal
logarithm `PowerSeries.logOf`, including when the entries of `M` are Laurent polynomials.
-/

namespace Turns.LogDet

noncomputable section

variable {ι R : Type*} [DecidableEq ι] [CommRing R]

section Jacobi
variable {S : Type*} [CommRing S] [Algebra R S] (D : Derivation R S S)

private lemma deriv_prod (s : Finset ι) (f : ι → S) :
    D (∏ i ∈ s, f i) = ∑ j ∈ s, ∏ i ∈ s, if i = j then D (f i) else f i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, D.leibniz, ih, smul_eq_mul, smul_eq_mul, Finset.mul_sum,
      Finset.sum_insert ha, add_comm]
    congr 1
    · rw [Finset.prod_insert ha, ite_eq_left rfl, mul_comm]
      congr 1
      refine Finset.prod_congr rfl fun i hi => ?_
      exact (ite_eq_right (show i ≠ a from fun h => ha (h ▸ hi))).symm
    · refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.prod_insert ha, ite_eq_right (show a ≠ i from fun h => ha (h ▸ hi))]

variable [Fintype ι]

/-- Jacobi's formula when the derivative of the matrix factors as `A * B`.
In the term differentiating column `j`, alternating multilinearity retains just
the multiple `B j j` of the original column. -/
theorem deriv_det (A B : Matrix ι ι S) (h : ∀ i j, D (A i j) = (A * B) i j) :
    D A.det = B.trace * A.det := by
  calc
    D A.det = ∑ j, (A.updateCol j (fun i => D (A i j))).det := by
      simp only [Matrix.det_apply, map_sum, Units.smul_def, map_zsmul, deriv_prod,
        Finset.smul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun σ _ => ?_
      congr 1
      apply Finset.prod_congr rfl
      intro i _
      rw [Matrix.updateCol_apply]
      split
      · subst j
        rfl
      · rfl
    _ = B.trace * A.det := by
      rw [Matrix.trace, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      simpa only [h, Matrix.mul_apply, smul_eq_mul, mul_comm, Matrix.diag_apply] using
        Matrix.det_updateCol_sum A j fun k => B k j

end Jacobi

open PowerSeries

variable [Fintype ι]

/-- The determinant as a series in the walk length variable `X`. -/
def detSeries (M : Matrix ι ι R) : R⟦X⟧ := (1 - (X : R⟦X⟧) • M.map C).det

@[simp] theorem constantCoeff_detSeries (M : Matrix ι ι R) :
    constantCoeff (detSeries M) = 1 := by
  rw [detSeries, RingHom.map_det, map_sub, map_one]
  have h : constantCoeff.mapMatrix ((X : R⟦X⟧) • M.map C) = 0 := by
    ext i j
    simp
  rw [h, sub_zero, Matrix.det_one]

/-- The series `-M - X M² - X² M³ - ⋯`. -/
private def resolvent (M : Matrix ι ι R) : Matrix ι ι R⟦X⟧ :=
  Matrix.of fun i j => mk fun n => -(M ^ (n + 1)) i j

private lemma coeff_resolvent (M : Matrix ι ι R) (n : ℕ) (i j : ι) :
    coeff n (resolvent M i j) = -(M ^ (n + 1)) i j := by
  simp [resolvent]

private lemma mul_resolvent (M : Matrix ι ι R) :
    (1 - (X : R⟦X⟧) • M.map C) * resolvent M = -M.map C := by
  rw [sub_mul, one_mul, Matrix.smul_mul]
  ext i j n
  rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.neg_apply, Matrix.map_apply,
    map_sub, map_neg, coeff_resolvent]
  cases n with
  | zero => simp
  | succ n =>
    rw [coeff_succ_X_mul, coeff_succ_C, Matrix.mul_apply, map_sum]
    simp only [Matrix.map_apply, coeff_C_mul, coeff_resolvent, mul_neg, Finset.sum_neg_distrib,
      ← Matrix.mul_apply, ← pow_succ', sub_self, neg_zero]

/-- Differentiating the determinant via the geometric expansion of `-M / (I - X M)`. -/
theorem derivative_detSeries (M : Matrix ι ι R) :
    d⁄dX (detSeries M) = (mk fun n => -(M ^ (n + 1)).trace) * detSeries M := by
  have h : (resolvent M).trace = mk fun n => -(M ^ (n + 1)).trace := by
    ext n
    simp [Matrix.trace, coeff_resolvent]
  rw [← h]
  apply deriv_det
  intro i j
  rw [mul_resolvent]
  simp [Matrix.one_apply, apply_ite]

/-- The trace identity in arbitrary characteristic, using the inverse with constant term one. -/
theorem coeff_logDerivative (M : Matrix ι ι R) (n : ℕ) :
    coeff n (d⁄dX (detSeries M) * (detSeries M).invOfUnit 1) = -(M ^ (n + 1)).trace := by
  rw [derivative_detSeries, mul_assoc, mul_invOfUnit _ 1 (constantCoeff_detSeries M),
    mul_one, coeff_mk]

variable [Algebra ℚ R]

/-- The formal chain rule for a power series with constant term one. -/
theorem derivative_logOf (f : R⟦X⟧) (hf : constantCoeff f = 1) :
    d⁄dX (logOf f) = d⁄dX f * f.invOfUnit 1 := by
  have hs : HasSubst (f - 1) := .of_constantCoeff_zero' (by simp [hf])
  have hsub := congrArg (substAlgHom (R := R) hs) (derivative_log_mul_one_add_X (A := R))
  rw [map_mul, map_add, map_one, coe_substAlgHom, subst_X hs, add_sub_cancel] at hsub
  rw [logOf_eq, derivative_subst hs, map_sub, derivative_one, sub_zero, mul_comm]
  congr 1
  exact left_inv_eq_right_inv hsub (mul_invOfUnit f 1 hf)

/-- Multiplying the logarithmic coefficient by the walk length recovers the negated trace. -/
theorem coeff_logDet_mul (M : Matrix ι ι R) (n : ℕ) :
    coeff (n + 1) (logOf (detSeries M)) * (n + 1 : R) = -(M ^ (n + 1)).trace := by
  rw [← coeff_derivative, derivative_logOf _ (constantCoeff_detSeries M), coeff_logDerivative]

/-- In positive degree `m`, the coefficient of `log det(I - X M)` is `-trace(M^m) / m`. -/
theorem coeff_logDet (M : Matrix ι ι R) (n : ℕ) :
    coeff (n + 1) (logOf (detSeries M)) =
      algebraMap ℚ R (-(n + 1 : ℚ)⁻¹) * (M ^ (n + 1)).trace := by
  have hn : (n + 1 : ℚ) ≠ 0 := by positivity
  rw [map_neg, neg_mul, ← mul_neg, ← coeff_logDet_mul, mul_comm (coeff _ _), ← mul_assoc]
  have h : algebraMap ℚ R (n + 1 : ℚ)⁻¹ * (n + 1 : R) = 1 := by
    simpa using congrArg (algebraMap ℚ R) (inv_mul_cancel₀ hn)
  rw [h, one_mul]

end
end Turns.LogDet
