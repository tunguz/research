import Turns.ReversalProjectionFaceValue

/-!
# Logarithmic derivatives on saturated faces

Although the original logarithm is taken in Y, its derivative in the
parameter is computed algebraically after transposition. The residual
Y-series of parameter order zero is divided out before taking a log.
-/
noncomputable section
namespace Turns.Projection.Jet.Face
open PowerSeries Turns.Reversal.ProjectionMoments Turns.RepeatDegree

variable {k : Type*} [CommRing k]

private theorem deriv_C (f : k⟦X⟧) (a : k) : d⁄dX (f*C a) = d⁄dX f * C a := by
  rw [Derivation.leibniz,derivative_C,smul_eq_mul,smul_eq_mul,mul_zero,zero_add,mul_comm]

theorem transpose_derivative [Algebra ℚ k] (F : k⟦X⟧⟦X⟧) (h : constantCoeff F = 1) :
    d⁄dX (transpose k (logOf F)) * transpose k F = d⁄dX (transpose k F) := by
  let Q := PowerSeries.map constantCoeff F
  have hq : constantCoeff Q = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply,coeff_map,coeff_zero_eq_constantCoeff_apply,h,map_one]
  obtain ⟨W,hw⟩ := (isUnit_iff_constantCoeff.mpr (hq.symm ▸ isUnit_one : IsUnit (constantCoeff Q))).exists_right_inv
  have hwc : constantCoeff W = 1 := by
    have e := congrArg constantCoeff hw
    rwa [map_mul,hq,one_mul,map_one] at e
  have hc : constantCoeff (PowerSeries.map C W) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply,coeff_map,coeff_zero_eq_constantCoeff_apply, hwc,map_one]
  have ht : constantCoeff (transpose k (F*PowerSeries.map C W)) = 1 := by
    rw [map_mul,Pole.transpose_map_C,map_mul,transpose_constant,constantCoeff_C]
    exact hw
  have e := Axis.derivative_logOf_mul_self _ ht
  rw [← transpose_log _ (by rw [map_mul,h,hc,one_mul]) ht,Axis.logOf_mul _ _ h hc,
    log_map C W hwc,map_add,Pole.transpose_map_C,map_mul (transpose k),Pole.transpose_map_C,
    map_add,derivative_C,add_zero,deriv_C,← mul_assoc] at e
  exact (show IsUnit (C W : k⟦X⟧⟦X⟧) from
    (isUnit_iff_constantCoeff.mpr (hwc.symm ▸ isUnit_one : IsUnit (constantCoeff W))).map C).mul_right_cancel e

theorem rows {F G : k⟦X⟧} (h : d⁄dX G * F = d⁄dX F) :
    coeff 1 G * constantCoeff F = coeff 1 F ∧
    2*coeff 2 G * (constantCoeff F)^2 =
      2*coeff 2 F * constantCoeff F - (coeff 1 F)^2 := by
  have h₀ := congrArg constantCoeff h
  rw [map_mul, ← coeff_zero_eq_constantCoeff_apply,← coeff_zero_eq_constantCoeff_apply (φ := d⁄dX F),
    coeff_derivative,coeff_derivative] at h₀
  simp only [Nat.cast_zero,zero_add,mul_one] at h₀
  have h₁ := congrArg (coeff 1) h
  rw [coeff_one_mul,← coeff_zero_eq_constantCoeff_apply (φ := d⁄dX G),coeff_derivative,
    coeff_derivative,coeff_derivative] at h₁
  norm_num at h₁
  exact ⟨h₀,by linear_combination constantCoeff F * h₁ - coeff 1 F * h₀⟩

variable {R : Type*} [CommRing R] [Algebra ℚ R] [Algebra ℚ k]
  (m : Face) (φ : R →+* k) (D : Input R)

def faceLog : k⟦X⟧⟦X⟧ := transpose k (m.push φ (logOf D.quotient))

theorem face_derivative (ha : φ D.a₀ = 0) (hr : φ D.ρ = 0) (hl : φ D.ℓ = 0) :
    let F := m.form (C (φ D.M)) (C (φ D.B)) (C (φ D.p)) (C (φ D.E)) (C (φ D.q))
    d⁄dX (m.faceLog φ D) * F = d⁄dX F := by
  dsimp only
  rw [← m.transposed_form φ D ha hr hl,faceLog,m.push_log φ D.quotient_good D.quotient_constant]
  exact transpose_derivative _ (m.push_constant φ D.quotient_constant)

theorem first (ha : φ D.a₀ = 0) (hr : φ D.ρ = 0) (hl : φ D.ℓ = 0) :
    coeff 1 (one.faceLog φ D) * (1-C (φ D.M)*X) = X*C (φ D.p)-2*C (φ D.E)*X^2 := by
  have h := (rows (one.face_derivative φ D ha hr hl)).1
  simpa [form,coeff_C,coeff_C_mul,coeff_X] using h

theorem mixed (ha : φ D.a₀ = 0) (hr : φ D.ρ = 0) (hl : φ D.ℓ = 0) :
    let M := C (φ D.M)
    let B := C (φ D.B)
    let P := C (φ D.p)
    let E := C (φ D.E)
    let Q := C (φ D.q)
    (coeff 2 (both.faceLog φ D) - coeff 2 (left.faceLog φ D) -
      coeff 2 (right.faceLog φ D)) * (r₀ M B X)^2 =
      -X^2 * (B*X*P - (1-M*X)*Q - E*X*(1-(M-B)*X))^2 := by
  intro M B P E Q
  have hb := (rows (both.face_derivative φ D ha hr hl)).2
  have hl' := (rows (left.face_derivative φ D ha hr hl)).2
  have hr' := (rows (right.face_derivative φ D ha hr hl)).2
  simp [form,coeff_C,coeff_C_mul,coeff_X_pow] at hb hl' hr'
  have he : r₂ P E Q X * r₀ M B X - r₁ M B P E Q X ^2 =
      -X^2 * (B*X*P - (1-M*X)*Q - E*X*(1-(M-B)*X))^2 :=
    ReversalMixed.mixed_square M B X P E Q
  rw [← he]
  have hu : IsUnit (2 : k⟦X⟧) := by
    simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr (show (2:ℚ) ≠ 0 by norm_num)).map
      (algebraMap ℚ k⟦X⟧)
  apply hu.mul_left_cancel
  dsimp only [M,B,P,E,Q] at *
  linear_combination hb - hl' - hr'

end Turns.Projection.Jet.Face
