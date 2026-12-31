import Turns.ReversalRepeatDegreeTranspose
import Turns.AxisStraight

/-! # Removing the repeated-axis factors from the projected logarithm -/
noncomputable section
namespace Turns.RepeatDegree
open PowerSeries Axis
open LaurentPolynomial (T)

variable {K : Type*} [Field K]

theorem ax_ray (j : Fin 3) (m : ℤ) :
    ax j (ray m (X : K⟦X⟧)) = C (axisPhase j m) * X := by
  rw [ray_X, map_mul, ax_x]
  fin_cases j <;> simp [ax, axisPhase, map_C, LaurentPolynomial.T, -LaurentPolynomial.single_eq_C_mul_T]

theorem ax_Y (j : Fin 3) : (ax j Y : Three K) =
    (1 - C (axisPhase j 1) * X) * (1 - C (axisPhase j (-1)) * X) := by
  simp only [Y, map_mul, map_sub, map_one, ax_ray]

theorem ax_Y_constant (j : Fin 3) : constantCoeff (ax j Y : Three K) = 1 := by
  simp [ax_Y]
  erw [sub_zero, one_mul]

theorem ax_Z_constant (j : Fin 3) : constantCoeff (ax j Z : Three K) = 0 := by
  simp [Z, ax_ray]

theorem rem_constant (j : Fin 3) : constantCoeff (remAxis j : Three K) = 0 := by
  have h := congrArg constantCoeff (rem_eq (R := K) j)
  simp only [map_mul, map_pow, map_sub, map_add, map_one, constantCoeff_X, ax_Z_constant,
    zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero] at h
  erw [sub_zero, sub_zero, one_mul, zero_pow (by decide : 2 ≠ 0)] at h
  exact h

theorem constant_raw (u b d e g i : K) :
    constantCoeff (transpose _ (tensor u b d e g i)) = 1 := by
  erw [transpose_constant (R := AxisRing K), ← total_eq]
  simp only [Algebraic.total, Algebraic.F, Algebraic.H, Algebraic.term, Algebraic.crossTerm,
    px, pz, pr, map_sub, map_mul, map_add, map_C, map_one, ax_Z_constant, rem_constant,
    map_pow, constantCoeff_X, zero_pow (by decide : 2 ≠ 0), map_zero, mul_zero, zero_mul,
    add_zero, one_mul, sub_self]
  exact sub_zero (1 : (AxisRing K)⟦X⟧)

theorem transpose_project (p : (Three K)⟦X⟧) :
    transpose _ (projectSeries p) = projectSeries (transpose _ p) := by
  ext1 m; ext1 n
  rw [coeff_transpose, projectSeries, coeff_mk, projectSeries, coeff_mk]
  change coeff m (projectAxis (projectAxis (projectAxis _))) =
    coeff n (projectAxis (projectAxis (projectAxis _)))
  rw [← project_coeff, ← project_coeff]
  exact congrArg project (coeff_transpose (R:=AxisRing K) p m n).symm

theorem projectSeries_add (p q : (Three K)⟦X⟧) :
    projectSeries (p+q) = projectSeries p + projectSeries q := by
  ext1 m
  simp only [projectSeries, coeff_mk, map_add, ct3_add]

theorem projectSeries_const (p : (Three K)⟦X⟧) (hp : constantCoeff p = 0) :
    constantCoeff (projectSeries p) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, projectSeries, coeff_mk,
    coeff_zero_eq_constantCoeff_apply, hp]
  ext1 m
  simp [ct3, projectAxis, ctCoeff]

theorem transposed_Y_constant (j : Fin 3) :
    constantCoeff (transpose _ (1+px-pz j : (Three K)⟦X⟧)) = 1 := by
  erw [transpose_constant (R:=AxisRing K)]
  simp only [px, pz, map_sub, map_add, map_one, map_C, map_pow, constantCoeff_X,
    zero_pow (by decide : 2 ≠ 0), ax_Z_constant, map_zero, add_zero]
  exact sub_zero (1 : (AxisRing K)⟦X⟧)

variable [CharZero K]

theorem projected_log_Y (j : Fin 3) (n : ℕ) :
    project (coeff n (logOf (ax j Y : Three K))) = 0 := by
  have h (m : ℤ) (hm : m ≠ 0) :
      project (coeff n (logOf (1-C (axisPhase j m : AxisRing K)*X))) = 0 := by
    simpa only [map_one, one_mul] using project_log_ray (1:K) j m hm n
  rw [ax_Y, Axis.logOf_mul _ _ (by simp) (by simp), map_add, map_add, h 1 (by decide),
    h (-1) (by decide), zero_add]

private theorem log_transpose_C {R : Type*} [CommRing R] [Algebra ℚ R]
    (p : R⟦X⟧) (hp : constantCoeff p = 1) :
    logOf (transpose R (C p)) = PowerSeries.map C (logOf p) := by
  rw [transpose_C]
  exact log_map (R:=R) (S:=R⟦X⟧) C p hp

theorem transposed_Y (j : Fin 3) :
    projectSeries (logOf (transpose _ (1+px-pz j : (Three K)⟦X⟧))) = 0 := by
  have h : (1+px-pz j : (Three K)⟦X⟧) = C (ax j Y) := by
    rw [Y_eq, map_sub, map_add, map_one, map_pow, ax_x, map_sub, map_add, map_one]; rfl
  rw [h]
  have he := log_transpose_C (R:=AxisRing K) (ax j Y) (ax_Y_constant (K:=K) j)
  refine (congrArg projectSeries he).trans ?_
  ext1 m; ext1 n
  rw [projectSeries, coeff_mk, coeff_map, map_zero, map_zero]
  rw [ct3, ← project_coeff, coeff_C]
  split
  · exact projected_log_Y j m
  · exact map_zero _

end Turns.RepeatDegree
