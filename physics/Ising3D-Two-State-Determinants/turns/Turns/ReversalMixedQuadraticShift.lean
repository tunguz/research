import Turns.ReversalMixedQuadraticShiftDefs

/-!
# Moving the linear factor past the moment extraction

Only coefficients at strictly positive Y-degree are compared. The boundary
at degree zero could receive contributions from negative Y-degrees.
-/

noncomputable section
namespace Turns.Reversal.ProjectionMoments.Pole.Explicit.Quadratic
open PowerSeries RepeatDegree Finset Turns.Projection.Jet.Face
variable {R : Type*} [CommRing R] {P : ℕ → ℕ → R⟦X⟧⟦X⟧}

theorem transposed_front (M B ρ ℓ : R) :
    transpose _ (front M B ρ ℓ) =
      C (1-C (C (M-B))*X) + X*C (C (C (ρ*M^2+ℓ)-C (M-B)*X)*X) := by
  simp only [front, map_add, map_mul, map_one, map_sub, map_pow, transpose_X,
    transpose_CX, transpose_CC]
  ring

theorem mulFront_zero (M B ρ ℓ : R) (r : ℕ) :
    mulFront M B ρ ℓ P 0 r = (1-C (C (M-B))*X)*P 0 r := by
  rw [mulFront,transposed_front,add_mul,map_add,coeff_C_mul,coeff_mk,mul_assoc X,
    coeff_zero_eq_constantCoeff_apply, map_mul,constantCoeff_X,zero_mul,add_zero]

theorem mulFront_succ (M B ρ ℓ : R) (n r : ℕ) :
    mulFront M B ρ ℓ P (n+1) r = (1-C (C (M-B))*X)*P (n+1) r +
      (C (C (ρ*M^2+ℓ)-C (M-B)*X)*X)*P n r := by
  rw [mulFront,transposed_front,add_mul,map_add,coeff_C_mul,coeff_mk,mul_assoc X,
    coeff_succ_X_mul,coeff_C_mul,coeff_mk]

private theorem shift_zero (M B : R) (F : R⟦X⟧⟦X⟧) (y j : ℕ) :
    coeff j (coeff (y+1) ((1-C (C (M-B))*X)*F)) =
      coeff j (coeff (y+1) F) - (M-B)*coeff j (coeff y F) := by
  rw [sub_mul,one_mul,map_sub,mul_assoc,coeff_C_mul,coeff_succ_X_mul,map_sub,coeff_C_mul]

private theorem shift_succ (M B ρ ℓ : R) (F : R⟦X⟧⟦X⟧) (y j : ℕ) :
    coeff j (coeff (y+1) (C (C (ρ*M^2+ℓ)-C (M-B)*X)*X*F)) =
      (ρ*M^2+ℓ)*coeff j (coeff y F) -
        (if j = 0 then 0 else (M-B)*coeff (j-1) (coeff y F)) := by
  rw [mul_assoc,coeff_C_mul,coeff_succ_X_mul,sub_mul,map_sub,coeff_C_mul,
    mul_assoc,coeff_C_mul]
  cases j with
  | zero => rw [ite_eq_left rfl,coeff_zero_eq_constantCoeff_apply (X * _),map_mul,
      constantCoeff_X,zero_mul,mul_zero]
  | succ j => rw [ite_eq_right (Nat.succ_ne_zero j),coeff_succ_X_mul,Nat.succ_sub_one]

theorem MoveCap.mulFront (h : MoveCap P) (M B ρ ℓ : R) :
    MoveCap (mulFront M B ρ ℓ P) := by
  rintro (_|n) r (_|y) j hj
  · rw [mulFront_zero,sub_mul,one_mul,map_sub,mul_assoc,coeff_C_mul,
      coeff_zero_eq_constantCoeff_apply (X * _),map_mul,constantCoeff_X,zero_mul,mul_zero,
      sub_zero,h _ _ _ _ hj]
  · rw [mulFront_zero,shift_zero,h _ _ _ _ hj,h _ _ _ _ hj,mul_zero,sub_zero]
  · rw [mulFront_succ,map_add,sub_mul,one_mul,map_sub,mul_assoc,coeff_C_mul,
      coeff_zero_eq_constantCoeff_apply (X * _),map_mul,constantCoeff_X,zero_mul,mul_zero,
      sub_zero,mul_assoc,coeff_C_mul,coeff_zero_eq_constantCoeff_apply (X * _),map_mul,
      constantCoeff_X,zero_mul,mul_zero,add_zero,h _ _ _ _ hj]
  · rw [mulFront_succ,map_add,map_add,shift_zero,shift_succ,ite_eq_right (by omega),
      h _ _ _ _ hj,h _ _ _ _ hj,h _ _ _ _ (by omega),h _ _ _ _ (by omega)]
    ring

private def offset (M B ρ ℓ : R) (P : ℕ → ℕ → R⟦X⟧⟦X⟧) (y n r j : ℕ) :=
  ρ^(r+j) * (coeff j (coeff (y+1+(r+j)) (mulFront M B ρ ℓ P n r)) -
    (coeff j (coeff (y+1+(r+j)) (P n r)) -
    (M-B)*coeff j (coeff (y+(r+j)) (P n r))))

private theorem offset_zero (M B ρ ℓ : R) (y r j : ℕ) :
    offset M B ρ ℓ P y 0 r j = 0 := by
  rw [offset,mulFront_zero,show y+1+(r+j) = y+(r+j)+1 by omega,shift_zero,sub_self,mul_zero]

private theorem offset_succ (M B ρ ℓ : R) (y n r j : ℕ) :
    offset M B ρ ℓ P y (n+1) r j =
    (ρ*M^2+ℓ) * (ρ^(r+j) * coeff j (coeff (y+(r+j)) (P n r))) -
    (if j = 0 then 0 else (M-B)*ρ *
       (ρ^(r+(j-1)) * coeff (j-1) (coeff (y+1+(r+(j-1))) (P n r)))) := by
  rw [offset,mulFront_succ,show y+1+(r+j) = y+(r+j)+1 by omega,map_add,map_add,
      shift_zero,shift_succ]
  cases j with
  | zero => rw [ite_eq_left rfl,ite_eq_left rfl]; ring
  | succ j =>
    rw [ite_eq_right (Nat.succ_ne_zero _),ite_eq_right (Nat.succ_ne_zero _),Nat.succ_sub_one,
      show y+1+(r+j) = y+(r+(j+1)) by omega, ← Nat.add_assoc r j, pow_succ]
    ring

private theorem offset_sum (h : MoveCap P) (M B ρ ℓ : R) (y n r : ℕ) :
    ∑ j ∈ range (n+1+1), offset M B ρ ℓ P y (n+1) r j =
    (ρ*M^2+ℓ) * (∑ j ∈ range (n+1), ρ^(r+j) * coeff j (coeff (y+(r+j)) (P n r))) -
    (M-B)*ρ * (∑ j ∈ range (n+1), ρ^(r+j) * coeff j (coeff (y+1+(r+j)) (P n r))) := by
  simp only [offset_succ, sum_sub_distrib, ← mul_sum]
  rw [sum_range_succ _ (n+1), h n _ _ _ (Nat.lt_succ_self n),mul_zero,add_zero,
    sum_range_succ' _ (n+1)]
  simp only [ite_eq_right (Nat.succ_ne_zero _), Nat.succ_sub_one, ite_true, add_zero, ← mul_sum]

private theorem correction (h : MoveCap P) (M B ρ ℓ : R) (N y : ℕ) :
    (∑ i ∈ window N, offset M B ρ ℓ P y i.1.1 i.1.2 i.2) =
      (if N = 0 then 0 else (ρ*M^2+ℓ)*coeff y (moved ρ P (N-1)) -
        (M-B)*ρ*coeff (y+1) (moved ρ P (N-1))) := by
  rw [window, sum_sigma]
  cases N with
  | zero => simp [offset_zero]
  | succ N =>
    rw [ite_eq_right (Nat.succ_ne_zero _),Nat.succ_sub_one, Nat.sum_antidiagonal_succ]
    simp only [offset_zero, sum_const_zero, zero_add,offset_sum h, sum_sub_distrib,
      ← mul_sum, moved, coeff_mk, window, sum_sigma, move]

theorem coeff_moved_mulFront (h : MoveCap P) (M B ρ ℓ : R) (N y : ℕ) :
    coeff (y+1) (moved ρ (mulFront M B ρ ℓ P) N) =
      coeff (y+1) (moved ρ P N) - (M-B)*coeff y (moved ρ P N) +
        (if N = 0 then 0 else (ρ*M^2+ℓ)*coeff y (moved ρ P (N-1)) -
          (M-B)*ρ*coeff (y+1) (moved ρ P (N-1))) := by
  rw [← correction h]
  simp only [moved, coeff_mk, move, offset, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  ring

end Turns.Reversal.ProjectionMoments.Pole.Explicit.Quadratic

