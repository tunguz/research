import EvansRecoverConstraints
import EvansDefect

/-! At m=1/2 the four-dimensional tangential trace and the radial
component separate the Hamiltonian constraint from the acceleration
terms. The coframe is invertible and the ten amplitudes can all be
read off at this latitude. -/
open Matrix Finset
set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section
namespace PC3461.Evans.Symbol

private theorem coframe_cancel {t : ℝ} (ht : 0 < t) (μ : ℝ)
    (A : Matrix (Fin 4) (Fin 4) ℝ)
    (h : (Geometry.coframe t μ)ᵀ * A * Geometry.coframe t μ = 0) : A = 0 := by
  let V : Matrix (Fin 4) (Fin 4) ℝ :=
    !![t⁻¹, 0, 0, 0;
       -(Geometry.cross t/fibre t)*t⁻¹, 1, 0, -μ/2;
       0, 0, 1, 0;
       0, 0, 0, 1]
  have hv : Geometry.coframe t μ * V = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [V, Geometry.coframe, Matrix.mul_apply, Matrix.one_apply,
        Fin.sum_univ_succ,ht.ne']
    ring
  have he := congrArg (fun B => Vᵀ * B * V) h
  rw [Matrix.mul_assoc,Matrix.mul_assoc,Matrix.mul_assoc,hv,
    ← Matrix.mul_assoc,← Matrix.transpose_mul,hv] at he
  simpa using he

private theorem amplitudes_cancel (E : Fin 10 → ℝ)
    (h : Geometry.amplitudes (1/2) E = 0) : E = 0 := by
  have hc (i j : Fin 4) := congrArg (fun B : Matrix (Fin 4) (Fin 4) ℝ => B i j) h
  have h00 := hc 0 0
  have h01 := hc 0 1
  have h02 := hc 0 2
  have h03 := hc 0 3
  have h11 := hc 1 1
  have h12 := hc 1 2
  have h13 := hc 1 3
  have h22 := hc 2 2
  have h23 := hc 2 3
  have h33 := hc 3 3
  norm_num [Geometry.amplitudes] at h00 h01 h02 h03 h11 h12 h13 h22 h23 h33
  funext i
  fin_cases i <;> norm_num <;> linarith

private theorem driver_radial (p : Domain) (E : Fin 10 → ℝ) (i : Idx) :
    driver p E i 4 = 0 := by
  simp [driver,orient_radial]

private theorem driver_cancel (p : Domain) (hm : p.m = 1/2) (E : Fin 10 → ℝ)
    (h : ∀ i j : Idx, i ≠ 4 → j ≠ 4 → driver p E i j = 0) : E = 0 := by
  have hr := p.hr
  apply amplitudes_cancel
  rw [← hm]
  apply coframe_cancel (t := p.r/(p.r+7/5)) (by positivity)
  ext i j
  have he := h i.castSucc j.castSucc (by fin_cases i <;> decide) (by fin_cases j <;> decide)
  unfold driver at he
  rw [orient_tangent] at he
  exact (mul_eq_zero.mp he).resolve_left (by positivity)

private theorem principal_tangent (D B : Field ℝ) {i j : Idx} (hi : i ≠ 4) (hj : j ≠ 4) :
    principal D B i j = -(1/2) * B 4 4 * D i j := by
  simp [principal,axis,hi,hj]
  ring

private theorem principal_radial (p : Domain) (E : Fin 10 → ℝ) :
    principal (driver p E) (inverse p) 4 4 =
      -(1/2) * (∑ i, ∑ j, inverse p i j * driver p E i j) := by
  have h (i : Idx) : driver p E 4 i = 0 :=
    (driver_symm p E 4 i).trans (driver_radial p E i)
  simp [principal,axis,h,driver_radial,Finset.sum_neg_distrib]

private theorem tangent_form (i j k : Idx) (hi : i ≠ 4) (hj : j ≠ 4) :
    constraintForm i j k = if k = 4 then
      4*(1-3*Scalar.m^2)*(met i j).v*(5*Scalar.r+26)*Scalar.inv {x:=1}*Scalar.rat 1 3
      else 0 := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    first | rfl | exact False.elim (hi rfl) | exact False.elim (hj rfl)

private theorem normal_inverse (p : Domain) :
    inverse p 4 4 = 4*p.r^2*(5*p.r+26)*(5*p.r+7)⁻¹ := by
  norm_num [inverse,metInv,Den.val,Scalar.val_nat 4 p,Scalar.val_nat 5 p,Scalar.val_nat 26 p]

private theorem constraint_tangent (p : Domain) (hm : p.m = 1/2) (C : Idx → ℝ)
    {i j : Idx} (hi : i ≠ 4) (hj : j ≠ 4) :
    (∑ k, (constraintForm i j k).val p * C k) =
      (1/2)*inverse p 4 4 * (background p i j * ((1/6)*p.r⁻¹^2*C 4)) := by
  rw [Finset.sum_eq_single 4]
  · rw [tangent_form _ _ _ hi hj,normal_inverse]
    have hr := p.hr
    norm_num [background,Den.val,hm,Scalar.val_nat 3 p,Scalar.val_nat 4 p,
      Scalar.val_nat 5 p,Scalar.val_nat 26 p]
    field_simp
    ring
  · intro k _ hk
    simp [tangent_form _ _ _ hi hj,hk]
  · simp

private theorem mixed_background (p : Domain) {i : Idx} (hi : i ≠ 4) :
    background p i 4 = 0 := by
  fin_cases i <;> first | exact False.elim (hi rfl) | norm_num [background,met]

private theorem driver_trace (p : Domain) (E : Fin 10 → ℝ) (z : ℝ)
    (h : ∀ i j : Idx, i ≠ 4 → j ≠ 4 → driver p E i j = background p i j * z) :
    (∑ i, ∑ j, inverse p i j * driver p E i j) = 4*z := by
  have he (i : Idx) :
      (∑ j, inverse p i j * driver p E i j) = if i = 4 then 0 else z := by
    by_cases hi : i = 4
    · have hd (j : Idx) : driver p E 4 j = 0 :=
        (driver_symm p E 4 j).trans (driver_radial p E j)
      simp [hi,hd]
    have hf (j : Idx) : driver p E i j = background p i j * z := by
      by_cases hj : j = 4
      · rw [hj,driver_radial,mixed_background p hi,zero_mul]
      · exact h i j hi hj
    simp only [hf,← mul_assoc,← Finset.sum_mul,ite_eq_right hi]
    have hg (j : Idx) : background p i j = (met j i).v.val p := by
      rw [background,of_apply,met_symm]
    simp only [hg,inverse,of_apply,metInv_left,ite_true,one_mul]
  simp only [he]
  norm_num [Fin.sum_univ_succ]
  ring

theorem recover_all (p : Domain) (hm : p.m = 1/2) (E : Fin 10 → ℝ) (C : Idx → ℝ)
    (h : ∀ i j, (∑ k, (constraintForm i j k).val p * C k) +
      principal (driver p E) (inverse p) i j = 0) : E = 0 ∧ C = 0 := by
  have hr := p.hr
  have hn : 0 < inverse p 4 4 := by rw [normal_inverse]; positivity
  let z := (1/6)*p.r⁻¹^2*C 4
  have ht (i j : Idx) (hi : i ≠ 4) (hj : j ≠ 4) :
      driver p E i j = background p i j * z := by
    have hor := h i j
    rw [constraint_tangent p hm C hi hj,principal_tangent (driver p E) (inverse p) hi hj] at hor
    apply mul_left_cancel₀ hn.ne'
    unfold z
    linarith only [hor]
  have hz : z = 0 := by
    have h44 := h 4 4
    rw [constraintForm_half p hm,ite_eq_left rfl,principal_radial,driver_trace p E z ht] at h44
    unfold z at *
    linarith only [h44]
  have hE : E = 0 := driver_cancel p hm E fun i j hi hj => by
    rw [ht i j hi hj,hz,mul_zero]
  refine ⟨hE, ?_⟩
  funext i
  have he := h i 4
  have hd (a b : Idx) : driver p E a b = 0 := by simp [driver,hE]
  rw [constraintForm_half p hm] at he
  simp only [principal,hd,mul_zero,add_zero,sub_zero,sum_const_zero] at he
  refine (mul_eq_zero.mp he).resolve_left ?_
  split
  · exact mul_ne_zero (neg_ne_zero.mpr (by norm_num)) (by positivity)
  · positivity

#print axioms recover_all
end PC3461.Evans.Symbol
