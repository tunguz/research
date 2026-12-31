import Turns.AxisMoments

/-!
# The one-axis factors at a repeated root

The power series variable counts individual bonds. The variable called
`X` in the paper is therefore `X ^ 2` in these formulas.
-/

noncomputable section
namespace Turns.RepeatDegree

open PowerSeries Axis
open LaurentPolynomial (T)

variable {R : Type*} [CommRing R]

abbrev AxisSeries (R : Type*) [CommRing R] := PowerSeries (LaurentPolynomial R)

def Z : AxisSeries R := ray 1 (X : R⟦X⟧) + ray (-1) (X : R⟦X⟧)
def Y : AxisSeries R := ray 1 (1-X : R⟦X⟧) * ray (-1) (1-X : R⟦X⟧)
def Yinv : AxisSeries R := ray 1 (mk 1 : R⟦X⟧) * ray (-1) (mk 1 : R⟦X⟧)

theorem Y_eq : (Y : AxisSeries R) = 1 + X^2 - Z := by
  have h : (ray 1 (X : R⟦X⟧) * ray (-1) (X : R⟦X⟧)) = X ^ 2 := by
    rw [ray_X, ray_X, mul_mul_mul_comm, ← map_mul, ← LaurentPolynomial.T_add]
    simp [sq]
  rw [Y, Z, map_sub, map_sub, map_one, map_one, ← h]
  ring

theorem Y_mul_Yinv : (Y * Yinv : AxisSeries R) = 1 := by
  rw [mul_comm, Y, Yinv, mul_mul_mul_comm, ← map_mul, ← map_mul,
    mk_one_mul_one_sub_eq_one, map_one, map_one, mul_one]

theorem projectAxis_one : projectAxis (1 : AxisSeries R) = 1 := by
  ext1 n
  rw [projectAxis, coeff_mk, ctCoeff, coeff_one, coeff_one]
  split <;> simp

theorem projectAxis_add (f g : AxisSeries R) :
    projectAxis (f + g) = projectAxis f + projectAxis g := by
  ext1 n
  simp [projectAxis, ctCoeff]

theorem projectAxis_neg (f : AxisSeries R) :
    projectAxis (-f) = -projectAxis f := by
  ext1 n
  simp [projectAxis, ctCoeff]

theorem projectAxis_sub (f g : AxisSeries R) :
    projectAxis (f - g) = projectAxis f - projectAxis g := by
  simp only [sub_eq_add_neg, projectAxis_add, projectAxis_neg]

theorem projectAxis_mul_Xpow (f : AxisSeries R) (m : ℕ) :
    projectAxis (f * X ^ m) = projectAxis f * X ^ m := by
  have h := projectAxis_mul f (X ^ m : R⟦X⟧)
  rw [map_pow, map_X] at h
  exact h

theorem projectAxis_Xpow (m : ℕ) :
    projectAxis (X ^ m : AxisSeries R) = X ^ m := by
  simpa only [one_mul, projectAxis_one] using projectAxis_mul_Xpow (1 : AxisSeries R) m

theorem ct_Yinv : projectAxis (Yinv : AxisSeries R) = expand 2 (by decide) (mk 1) := by
  ext1 n
  rw [projectAxis, coeff_mk, Yinv]
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
  · rw [ctCoeff_even_rays, coeff_expand_mul, coeff_mk]
    simp
  · rw [ctCoeff_odd_rays, coeff_expand_of_not_dvd _ _ _ (by omega)]

theorem ct_variation :
    projectAxis (((X^2) * Z - (X^2)^2) * Yinv : AxisSeries R) =
      expand 2 (by decide) (X^2 * mk 1) := by
  have hz : (Z : AxisSeries R) = 1 + X^2 - Y := by rw [Y_eq]; ring
  have he : (((X^2) * Z - (X^2)^2) * Yinv : AxisSeries R) = Yinv * X^2 - X^2 := by
    rw [hz]
    linear_combination -X^2 * (Y_mul_Yinv (R := R))
  have h : (mk 1 * X - X : R⟦X⟧) = X^2 * mk 1 := by
    linear_combination X * (mk_one_mul_one_sub_eq_one R)
  rw [he, projectAxis_sub, projectAxis_mul_Xpow, projectAxis_Xpow, ct_Yinv, ← h,
    map_sub, map_mul, expand_X]

theorem coeff_variation (R : Type*) [CommRing R] {k : ℕ} (hk : 2 ≤ k) :
    coeff (2*k) (projectAxis (((X^2) * Z - (X^2)^2) * Yinv : AxisSeries R)) = 1 := by
  rw [ct_variation, coeff_expand_mul, coeff_X_pow_mul', ite_eq_left hk, coeff_mk]
  rfl

end Turns.RepeatDegree
