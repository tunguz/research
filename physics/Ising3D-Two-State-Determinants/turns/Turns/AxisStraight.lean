import Turns.AxisLog
import Turns.AxisProjection

/-!
# No straight contribution to the projected logarithm

The nonconstant term of each straight determinant factor carries a nonzero
Laurent displacement. All its positive powers still have nonzero displacement,
so the logarithm vanishes after projection, degree by degree.
-/

noncomputable section

namespace Turns.Axis

open PowerSeries
open LaurentPolynomial (T)

variable {K : Type*} [Field K]

/-- Displacement `m` on one of the three axes. -/
def axisPhase (i : Fin 3) (m : ℤ) : AxisRing K :=
  ![T m, LaurentPolynomial.C (T m), LaurentPolynomial.C (LaurentPolynomial.C (T m))] i

theorem axisPhase_pow (i : Fin 3) (m : ℤ) (k : ℕ) :
    (axisPhase i m : AxisRing K) ^ k = axisPhase i (k*m) := by
  fin_cases i <;> simp [axisPhase, ← map_pow, LaurentPolynomial.T_pow]

theorem project_axisPhase (i : Fin 3) {m : ℤ} (hm : m ≠ 0) :
    project (axisPhase i m : AxisRing K) = 0 := by
  change (((axisPhase i m : AxisRing K).coeff 0).coeff 0).coeff 0 = 0
  fin_cases i <;> simp [axisPhase, hm]

/-- Six oriented rays, each with two straight states. -/
def straightDetSeries (a : K) : PowerSeries (AxisRing K) :=
  ∏ r : Fin 3 × Bool, (1 - C (embed a * axisPhase r.1 (if r.2 then 1 else -1)) * X)^2

@[simp] theorem constantCoeff_straightDetSeries (a : K) :
    constantCoeff (straightDetSeries a) = 1 := by
  simp [straightDetSeries]
  erw [sub_zero (1 : AxisRing K), one_pow, one_pow]

variable [CharZero K]

private theorem coeff_linear_pow {S : Type*} [CommRing S] (x : S) (n k : ℕ) :
    coeff n ((C x * X) ^ k) = if n = k then x ^ k else 0 := by
  rw [mul_pow, ← map_pow, coeff_C_mul_X_pow]

/-- A single straight factor, for any nonzero displacement along its axis. -/
theorem project_log_ray (a : K) (i : Fin 3) (m : ℤ) (hm : m ≠ 0) (n : ℕ) :
    project (coeff n (logOf (1 - C (embed a * axisPhase i m) * X))) = 0 := by
  erw [coeff_log_complement (C (embed a * axisPhase i m) * X) (by simp) n, map_sum]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hk : k = 0
  · simp [hk]
  erw [coeff_linear_pow (embed a * axisPhase i m) n k]
  split
  · erw [← embed_rat, project_embed_mul, mul_pow (embed a) (axisPhase i m) k,
      ← map_pow, axisPhase_pow, project_embed_mul,
      project_axisPhase i (mul_ne_zero (by exact_mod_cast hk) hm), mul_zero, mul_zero]
  · simp

private theorem logOf_prod_straight {S ι : Type*} [CommRing S] [Algebra ℚ S]
    (x : ι → S) (t : Finset ι) :
    logOf (∏ i ∈ t, (1 - C (x i) * X)^2) =
      ∑ i ∈ t, (logOf (1 - C (x i) * X) + logOf (1 - C (x i) * X)) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    have h := logOf_mul (1 : S⟦X⟧) 1 (by simp) (by simp)
    rw [one_mul] at h
    rw [Finset.prod_empty, Finset.sum_empty]
    exact add_left_cancel (h.symm.trans (add_zero _).symm)
  | @insert i t hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, logOf_mul _ _ (by simp) (by simp),
      ih, sq, logOf_mul _ _ (by simp) (by simp)]

theorem project_log_straight (a : K) (n : ℕ) :
    project (coeff n (logOf (straightDetSeries a))) = 0 := by
  let x := fun r : Fin 3 × Bool => embed a * axisPhase r.1 (if r.2 then 1 else -1)
  erw [straightDetSeries, logOf_prod_straight x Finset.univ, map_sum, map_sum]
  apply Finset.sum_eq_zero
  intro r _
  have hm : (if r.2 then (1 : ℤ) else -1) ≠ 0 := by split <;> decide
  rw [map_add, map_add]
  erw [project_log_ray a r.1 _ hm, zero_add]

end Turns.Axis
