import Turns.LiftLog
import Turns.LiftPressure
import Turns.LiftWitness
import Turns.PressureTwo
import Turns.UnitSeed

/-! # From the unit coefficients to the scaled logarithm of the walk determinant -/

noncomputable section
namespace Turns.Lift

open MvPolynomial Binary.Packed

/-- Evaluation of the integral exponential coefficients at complex turn entries. -/
def unitAt (x : Fin 96 → ℂ) (n : ℕ) : ℂ := aeval x (Unit.unit n)

/-- Coefficients of the scaled constant Laurent term of the formal log determinant. -/
def logAt (x : Fin 96 → ℂ) (n : ℕ) : ℂ :=
  PowerSeries.coeff n ((1 / 4 : ℂ) • Walk.ctLogDet (Unit.blocks x))

@[simp] theorem unitAt_zero (x : Fin 96 → ℂ) : unitAt x 0 = 1 := by
  rw [unitAt, Unit.unit_zero, map_one]

@[simp] theorem unitAt_two (x : Fin 96 → ℂ) : unitAt x 2 = 0 := by
  rw [unitAt, Unit.unit_two, map_zero]

theorem unitAt_odd (x : Fin 96 → ℂ) (n : ℕ) (h : n % 2 = 1) : unitAt x n = 0 := by
  rw [unitAt, Unit.unit_odd n h, map_zero]

theorem unitAt_rec (x : Fin 96 → ℂ) (n : ℕ) :
    ((n+1 : ℕ) : ℂ) * unitAt x (n+1) =
      ∑ k ∈ Finset.range (n+1), -Walk.moment (Unit.blocks x) (k+1) * unitAt x (n-k) := by
  simpa only [unitAt, map_mul, map_natCast, map_sum, map_neg, Walk.map_moment, Unit.aeval_T]
    using congrArg (aeval x) (Unit.unit_rec n)

theorem logAt_mul (x : Fin 96 → ℂ) (n : ℕ) :
    ((n+1 : ℕ) : ℂ) * 4 * logAt x (n+1) = -Walk.moment (Unit.blocks x) (n+1) := by
  rw [logAt, PowerSeries.coeff_smul, smul_eq_mul, Nat.cast_succ, ← Walk.ct_mul]
  ring

theorem logAt_two (x : Fin 96 → ℂ) : logAt x 2 = 0 := by
  have h := logAt_mul x 1
  rw [show Walk.moment (Unit.blocks x) (1 + 1) = 0 from Unit.moment_two _, neg_zero] at h
  exact (mul_eq_zero.mp h).resolve_left (by norm_num)

theorem logAt_odd (x : Fin 96 → ℂ) (n : ℕ) (h : n % 2 = 1) : logAt x n = 0 := by
  cases n with
  | zero => contradiction
  | succ n =>
    have he := logAt_mul x n
    rw [Unit.moment_odd _ _ h, neg_zero] at he
    exact (mul_eq_zero.mp he).resolve_left (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)) (by norm_num))

theorem logAt_rec (x : Fin 96 → ℂ) {n : ℕ} (i : Fin n) :
    LogRec (fun j => aeval x (Unit.F n j)) (fun j => logAt x (2*j.val+4)) i := by
  refine logRec_of_full (unitAt x) (logAt x) (unitAt_zero x) (logAt_odd x)
    (logAt_two x) (unitAt_two x) ?_ i
  intro m
  simp_rw [logAt_mul]
  exact unitAt_rec x m

end Turns.Lift
