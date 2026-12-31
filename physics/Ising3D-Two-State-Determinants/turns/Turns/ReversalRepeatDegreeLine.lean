import Turns.ReversalRepeatDegreeBridge
import Turns.ReversalRepeatVariation

/-! # The determinant defect line in the bond expansion -/
noncomputable section
namespace Turns.Repeated
open PowerSeries Axis RepeatDegree

variable (K : Type*) [Field K] [CharZero K]

def rawLine : (Three K)⟦X⟧ :=
  ReversalTensor.invariantTensor (line (C (algebraMap ℚ (Three K) (1/2))) X)
    px pz

def bondLine := transpose (AxisRing K) (rawLine K)

theorem line_half : (2 : Three K) * algebraMap ℚ _ (1/2) = 1 := by
  simpa only [map_mul, map_ofNat, map_one] using
    congrArg (algebraMap ℚ (Three K)) (show (2 : ℚ)*(1/2)=1 by norm_num)

omit [CharZero K] in
theorem line_inverse (j : Fin 3) : (1+X^2-inc j Z)*inc j Yinv = (1 : Three K) := by
  have he := congrArg (inc j) (Y_mul_Yinv (R := K))
  rw [Y_eq, map_mul, map_sub, map_add, map_pow, inc_X, map_one] at he
  exact he

theorem first_constant : constantCoeff (firstSeries K) = 1 := by
  rw [firstSeries, quotient_eq (R:=Three K) (line_half K)]
  have hs (j : Fin 3) : constantCoeff (single (X^2) (inc j Z) (inc j Yinv) : (Three K)⟦X⟧) = 1 :=
    single_zero (R:=Three K) (X^2) (inc j Z) (inc j Yinv) (line_inverse K j)
  simp only [map_mul, hs, one_mul]

omit [CharZero K] in
theorem inverse_constant (j : Fin 3) : constantCoeff (inc j Yinv : Three K) = 1 := by
  have h := congrArg constantCoeff (line_inverse K j)
  have hz : constantCoeff (inc j Z : Three K) = 0 := ax_Z_constant j
  rw [map_mul, map_sub, map_add, map_pow, constantCoeff_X, zero_pow (by decide : 2 ≠ 0),
    hz, map_one, add_zero] at h
  erw [sub_zero, one_mul] at h
  exact h

private theorem zero_case {R : Type*} [CommRing R] (a : R) :
    (1 - 0 + a*(0-0)-0) * (1 - 0 + a*(0-0)-0) * (1 - 0 + a*(0-0)-0) = 1 := by
  simp

theorem first_constant' : constantCoeff (transpose _ (firstSeries K)) = 1 := by
  erw [transpose_constant (R:=AxisRing K)]
  rw [firstSeries, quotient_eq (R:=Three K) (line_half K)]
  have hz (j : Fin 3) : constantCoeff (inc j Z : Three K) = 0 := ax_Z_constant j
  simp only [single, numerator, map_mul, map_C, map_pow, map_sub, map_add, map_one,
    constantCoeff_X, zero_pow (by decide : 2 ≠ 0), hz, inverse_constant,
    map_zero, add_zero, mul_zero, mul_one]
  exact zero_case (R:=(AxisRing K)⟦X⟧) _

omit [CharZero K] in
private theorem line_inverse_product (j : Fin 3) :
    (1+px-pz j) * C (inc j Yinv : Three K) = 1 := by
  have h := congrArg C (line_inverse K j)
  rw [map_mul, map_sub, map_add, map_one] at h
  exact h

private theorem rearrange {R : Type*} [CommRing R] (p a b c d e f : R)
    (ha : a*d=1) (hb : b*e=1) (hc : c*f=1) : p = a*b*c*(p*(d*e*f)) := by
  rw [mul_left_comm, mul_mul_mul_comm _ _ _ f, hc, mul_one, mul_mul_mul_comm, ha, hb, one_mul, mul_one]

theorem rawLine_eq :
    rawLine K = (1+px-pz 0)*(1+px-pz 1)*(1+px-pz 2)*firstSeries K := by
  have h : firstSeries K = rawLine K *
      (C (inc 0 Yinv) * C (inc 1 Yinv) * C (inc 2 Yinv)) := by
    rw [firstSeries, quotient, map_mul, map_mul]
    rfl
  rw [h]
  exact rearrange (R:=(Three K)⟦X⟧) _ _ _ _ _ _ _ (line_inverse_product K 0)
    (line_inverse_product K 1) (line_inverse_product K 2)

theorem bondLine_log (m n : ℕ) :
    coeff m (coeff n (projectSeries (logOf (bondLine K)))) =
      coeff n (ct3 (coeff m (logOf (firstSeries K)))) := by
  rw [bondLine, rawLine_eq, project_normalized_log _ (first_constant K) (first_constant' K),
    coeff_transpose, projectSeries, coeff_mk]

end Turns.Repeated
