import Turns.UnitCoeffs

/-! # Interpretation over a rational algebra

For arbitrary turn parameters, evaluating the integral coefficient polynomials
recovers the formal exponential of the Laurent constant term of the log determinant.
-/

noncomputable section
namespace Turns.Unit

open Walk PowerSeries
open MvPolynomial (aeval)

variable {R : Type*} [CommRing R] (x : Fin 96 → R)

/-- The integral polynomial unit evaluated at the given turn parameters. -/
def series : R⟦X⟧ := mk fun n => aeval x (unit n)

@[simp] theorem coeff_series (n : ℕ) : coeff n (series x) = aeval x (unit n) :=
  coeff_mk _ _

@[simp] theorem constantCoeff_series : constantCoeff (series x) = 1 := by
  simp [series]

theorem derivative_series :
    d⁄dX (series x) = (mk fun n => -moment (blocks x) (n+1)) * series x := by
  ext n
  rw [coeff_derivative, mul_comm, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simpa only [coeff_series, coeff_mk, map_add, map_one, map_mul, map_natCast, map_sum, map_neg, map_moment,
    aeval_T, Nat.cast_succ] using congrArg (aeval x) (unit_rec n)

variable [Algebra ℚ R]

/-- Take the displacement-zero coefficient after the formal logarithm. -/
def ctLog : R⟦X⟧ :=
  mk fun n => (coeff n (logOf (LogDet.detSeries (symbol (blocks x))))).coeff 0

theorem derivative_ctLog :
    d⁄dX (ctLog x) = mk fun n => -moment (blocks x) (n+1) := by
  ext n
  rw [coeff_derivative, ctLog, coeff_mk, coeff_mk, ← Nat.cast_succ,
    ← AddMonoidAlgebra.coeff_mul_natCast, Nat.cast_succ, LogDet.coeff_logDet_mul,
    AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply]
  rfl

theorem log_series : logOf (series x) = ctLog x := by
  have : HasUniqueDiv R := .of_module_rat _
  refine derivative.ext ?_ ?_
  · rw [LogDet.derivative_logOf _ (constantCoeff_series x), derivative_series, mul_assoc,
      mul_invOfUnit _ 1 (constantCoeff_series x), mul_one, derivative_ctLog]
  · rw [constantCoeff_logOf (constantCoeff_series x), ← coeff_zero_eq_constantCoeff_apply,
      ctLog, coeff_mk, coeff_zero_eq_constantCoeff_apply,
      constantCoeff_logOf (LogDet.constantCoeff_detSeries _)]
    simp

theorem series_eq_exp_ctLog : series x = (exp R).subst (ctLog x) := by
  have hs : HasSubst (series x - 1) := .of_constantCoeff_zero' (by simp)
  have h := congrFun (subst_comp_subst (R := R) (S := R) HasSubst.log hs) (exp R)
  rw [Function.comp_apply, subst_exp_log, ← coe_substAlgHom hs, map_add, map_one,
    coe_substAlgHom, subst_X hs, add_comm, sub_add_cancel] at h
  rw [← log_series, logOf_eq, ← h]

end Turns.Unit
