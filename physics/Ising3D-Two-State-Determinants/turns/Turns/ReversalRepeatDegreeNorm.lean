import Turns.ReversalRepeatNest
import Turns.LaurentNorm
import Turns.LogDet

/-!
# Identifying the integral norm with the projected exponential

The unique ghost recurrence is solved before restricting to the
repeated-root family. All denominators occur in characteristic zero.
-/
noncomputable section
namespace Turns.RepeatDegree
open PowerSeries

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Coefficientwise projection of the ordinary logarithm, using the
displacement-index representation of Laurent polynomials. -/
def ghostLog (Q : LaurentNorm.Series R) : R⟦X⟧ :=
  mk fun n => (coeff n (logOf Q)).coeff 0

theorem ghostLog_constant {Q : LaurentNorm.Series R} (h : constantCoeff Q = 1) :
    constantCoeff (ghostLog Q) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, ghostLog, coeff_mk,
    coeff_zero_eq_constantCoeff_apply, constantCoeff_logOf h]
  rfl

theorem ghostLog_derivative {Q : LaurentNorm.Series R} (h : constantCoeff Q = 1) :
    derivative (ghostLog Q) = mk (LaurentNorm.ghost Q) := by
  ext1 n
  rw [coeff_derivative, ghostLog, coeff_mk, coeff_mk, LaurentNorm.ghost,
    LaurentNorm.logarithmic, mul_comm (invOfUnit _ _), ← LogDet.derivative_logOf _ h,
    coeff_derivative, mul_comm _ (_+1 : Walk.Laurent R)]
  have hs : (n + 1 : Walk.Laurent R) = AddMonoidAlgebra.single 0 (n+1 : R) := by
    change _ = (AddMonoidAlgebra.singleZeroRingHom : R →+* Walk.Laurent R) (n+1)
    rw [map_add, map_one, map_natCast]
  rw [hs, AddMonoidAlgebra.coeff_single_mul_apply, neg_zero, zero_add, mul_comm]

theorem ghost_exp_solves {Q : LaurentNorm.Series R} (h : constantCoeff Q = 1) :
    LaurentNorm.Solves Q ((PowerSeries.exp R).subst (ghostLog Q)) := by
  have hc := ghostLog_constant h
  constructor
  · rw [constantCoeff_eq, constantCoeff_subst_of_constantCoeff_zero
      (by rw [← constantCoeff_eq, hc]), constantCoeff_exp, map_one]
  intro n
  have hs := HasSubst.of_constantCoeff_zero' hc
  have hd : derivative ((PowerSeries.exp R).subst (ghostLog Q)) =
      mk (LaurentNorm.ghost Q) * ((PowerSeries.exp R).subst (ghostLog Q)) := by
    rw [derivative_subst hs, derivative_exp, ghostLog_derivative h, mul_comm]
  have he := congrArg (coeff n) hd
  rw [coeff_derivative, mul_comm (coeff (n+1) _), coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at he
  simpa only [coeff_mk, Nat.cast_succ] using he

theorem ghost_exp [IsDomain R] [CharZero R] {Q : LaurentNorm.Series R}
    (h : constantCoeff Q = 1) :
    LaurentNorm.normSeries Q = (PowerSeries.exp R).subst (ghostLog Q) :=
  (LaurentNorm.solves h).unique (ghost_exp_solves h)

variable {K : Type*} [Field K] [CharZero K]

theorem projected_log {Q : LaurentNorm.Series (K⟦X⟧)} (h : constantCoeff Q = 1) :
    ghostLog Q = projectSeries (logOf (PowerSeries.map (nest K) Q)) := by
  ext1 n
  rw [log_map _ _ h, projectSeries, coeff_mk, coeff_map, project_nest, ghostLog, coeff_mk]

theorem projected_norm {Q : LaurentNorm.Series (K⟦X⟧)} (h : constantCoeff Q = 1) :
    LaurentNorm.normSeries Q = normSeries (PowerSeries.map (nest K) Q) := by
  let : CharZero K⟦X⟧ := ⟨fun m n he => by
    have ht := congrArg constantCoeff he
    rw [map_natCast, map_natCast] at ht
    exact Nat.cast_injective (R:=K) ht⟩
  rw [ghost_exp h, projected_log h, normSeries]

end Turns.RepeatDegree
