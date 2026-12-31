import Turns.ReversalWalkTensor
import Turns.ReversalRepeatDegreeBounds
import Turns.AxisLog

/-!
# First variation of the repeated-root tensor

Use the formal variable J outside the step series. On the line where the six
deviations vanish the actual invariant tensor is a product of three identical
axis expressions in independent phases. After removal of the straight part
the constant coefficient in J is one. Thus the linear coefficient of the
formal logarithm is its first variation.
-/

noncomputable section
namespace Turns.Repeated

open ReversalTensor RepeatDegree Axis PowerSeries

variable {R : Type*} [CommRing R]

/-- The origin of the six deviations with determinant defect J. The
parameter h is 1/2, kept as a ring element for use before reduction. -/
def line (h J : R) : Fin 9 → R := ![1,0,-1,0,0,h,0,J-h,0]

def numerator (J x z : R) := 1 + x - z + J * (x*z-x^2) - J^2*x^2

theorem line_beta (h J : R) : beta (line h J) = 1 + J := by
  simp [line, beta]
  ring

theorem line_axis {h : R} (hh : 2*h=1) (J x z : R) :
    F (line h J) x z = numerator J x z ∧ H (line h J) x z = numerator J x z := by
  have he : H (line h J) x z = F (line h J) x z := by
    simp [H, F, xi, diff, line]
  rw [he, and_self]
  simp only [F, xi, line_beta]
  simp [line, ReversalTensor.factor, diff, alpha, numerator]
  linear_combination (x + (1+J)*x^2 - x*z)*hh

theorem line_tensor {h : R} (hh : 2*h=1) (J x : R) (z : Fin 3 → R) :
    invariantTensor (line h J) x z =
      numerator J x (z 0) * numerator J x (z 1) * numerator J x (z 2) := by
  simp only [invariantTensor, tensor, (line_axis hh _ _ _).1, (line_axis hh _ _ _).2,
    sub_self, zero_mul, add_zero, show line h J 4 = 0 by rfl, sub_zero]

/-- Power series in J with coefficients in the step-series ring. -/
def quotient (h x : R) (z yinv : Fin 3 → R) : R⟦X⟧ :=
  invariantTensor (line (C h) X) (C x) (C ∘ z) * C (yinv 0 * yinv 1 * yinv 2)

def single (x z yinv : R) : R⟦X⟧ := numerator X (C x) (C z) * C yinv

theorem quotient_eq {h : R} (hh : 2*h=1) (x : R) (z yinv : Fin 3 → R) :
    quotient h x z yinv = single x (z 0) (yinv 0) * single x (z 1) (yinv 1) *
      single x (z 2) (yinv 2) := by
  have hh' : 2 * C h = 1 := by simpa only [map_mul, map_ofNat, map_one] using congrArg (C : R →+* R⟦X⟧) hh
  simp only [quotient, line_tensor hh', Function.comp_apply, map_mul, single]
  ring

theorem single_zero (x z yinv : R) (hy : (1+x-z)*yinv = 1) :
    constantCoeff (single x z yinv) = 1 := by
  simpa [single, numerator] using hy

theorem single_first (x z yinv : R) :
    coeff 1 (single x z yinv) = (x*z - x^2)*yinv := by
  simp [single, numerator, coeff_one_mul, coeff_X_pow, coeff_one]

theorem first_log [Algebra ℚ R] (f : R⟦X⟧) (hf : constantCoeff f = 1) :
    coeff 1 (logOf f) = coeff 1 f := by
  have ht := congrArg (coeff 0) (derivative_logOf_mul_self f hf)
  rw [coeff_zero_eq_constantCoeff_apply, map_mul, hf, mul_one,
    ← coeff_zero_eq_constantCoeff_apply, coeff_derivative, coeff_derivative] at ht
  simpa using ht

theorem line_derivative [Algebra ℚ R] {h : R} (hh : 2*h=1) (x : R) (z yinv : Fin 3 → R)
    (hy : ∀ j, (1+x-z j)*yinv j = 1) :
    coeff 1 (logOf (quotient h x z yinv)) =
      (x*z 0 - x^2)*yinv 0 + (x*z 1 - x^2)*yinv 1 + (x*z 2 - x^2)*yinv 2 := by
  rw [quotient_eq hh]
  rw [first_log]
  · simp only [coeff_one_mul, map_mul, single_zero _ _ _ (hy _), single_first, mul_one]
  · simp only [map_mul, single_zero _ _ _ (hy _), one_mul]

/-- The three inclusions into nested Laurent polynomials. -/
def inc (i : Fin 3) : AxisSeries R →+* Three R :=
  let c₁ := (LaurentPolynomial.C (R := R))
  let c₂ := (LaurentPolynomial.C (R := LaurentPolynomial R))
  let c₃ := (LaurentPolynomial.C (R := LaurentPolynomial (LaurentPolynomial R)))
  ![PowerSeries.map (AddMonoidAlgebra.mapRingHom ℤ (c₂.comp c₁)),
    (PowerSeries.map c₃).comp (PowerSeries.map (AddMonoidAlgebra.mapRingHom ℤ c₁)),
    (PowerSeries.map c₃).comp (PowerSeries.map c₂)] i

theorem inc_X (i : Fin 3) :
    inc i (X : AxisSeries R) = X := by
  fin_cases i <;> simp [inc]

theorem ct3_inc (i : Fin 3) (f : AxisSeries R) :
    ct3 (inc i f) = projectAxis f := by
  fin_cases i
  · simpa [ct3, inc, independentProduct, projectAxis_one] using projectAxis_independentProduct f 1 1
  · simpa [ct3, inc, independentProduct, projectAxis_one] using projectAxis_independentProduct 1 f 1
  · simpa [ct3, inc, independentProduct, projectAxis_one] using projectAxis_independentProduct 1 1 f

private theorem ct3_inc_quad (j : Fin 3) (t z y : AxisSeries R) :
    ct3 ((inc j t*inc j z - (inc j t)^2)*inc j y) =
    projectAxis ((t*z - t^2)*y) := by
  rw [← ct3_inc j, map_mul, map_sub, map_mul, map_pow]

private theorem ct3_inc_var (j : Fin 3) :
    ct3 ((X^2*inc j Z - (X^2)^2)*inc j Yinv : Three R) =
      projectAxis ((X^2*Z - (X^2)^2) * Yinv : AxisSeries R) := by
  have h := ct3_inc_quad j (X^2 : AxisSeries R) Z Yinv
  rw [map_pow, inc_X] at h
  exact h

variable (K : Type*) [Field K] [CharZero K]

def firstSeries : (Three K)⟦X⟧ :=
  quotient (algebraMap ℚ _ (1/2)) (X ^ 2) (fun j => inc j Z) (fun j => inc j Yinv)

set_option maxHeartbeats 1300000 in
theorem first_log_series :
    ct3 (coeff 1 (logOf (firstSeries K))) =
      projectAxis ((X^2*Z - (X^2)^2) * Yinv : AxisSeries K) +
      projectAxis ((X^2*Z - (X^2)^2) * Yinv : AxisSeries K) +
      projectAxis ((X^2*Z - (X^2)^2) * Yinv : AxisSeries K) := by
  have hh : (2 : Three K) * algebraMap ℚ _ (1/2) = 1 := by
    simpa only [map_mul, map_ofNat, map_one] using
      congrArg (algebraMap ℚ (Three K)) (show (2 : ℚ)*(1/2)=1 by norm_num)
  have hy (j : Fin 3) : (1+X^2-inc j Z)*inc j Yinv = (1 : Three K) := by
    have he := congrArg (inc j) (Y_mul_Yinv (R := K))
    rw [Y_eq, map_mul, map_sub, map_add, map_pow, inc_X, map_one] at he
    exact he
  rw [firstSeries, line_derivative (R := Three K) hh (X^2) (fun j => inc j Z) (fun j => inc j Yinv) hy, ct3_add, ct3_add, ct3_inc_var, ct3_inc_var, ct3_inc_var]

/-- Division by three takes place after summing the three equal terms and
before reduction. This coefficient formula holds for every n at least two. -/
theorem variation_value (n : ℕ) (hn : 2 ≤ n) :
    -(n : K) / 3 * coeff (2*n) (ct3 (coeff 1 (logOf (firstSeries K)))) = -(n : K) := by
  rw [first_log_series, map_add, map_add, coeff_variation K hn]
  ring

end Turns.Repeated

