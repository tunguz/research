import Turns.ReversalMixedQuadraticShift
import Turns.ReversalMixedQuadraticSum

/-!
# Terms of the moving quadratic factor in the two remaining indices

Taking an explicit ρ or ℓ coefficient lowers the simultaneous total
degree by one. At degree zero in that index the corresponding summand
is absent.
-/

noncomputable section
namespace Turns.Reversal.ProjectionMoments.Pole.Explicit.Quadratic
open PowerSeries Turns.Projection.Mixed Turns.ReversalMixed.QPower
variable {R : Type*} [CommRing R]

def view (P : ℕ → ℕ → R⟦X⟧⟦X⟧⟦X⟧⟦X⟧) (j k : ℕ) : R⟦X⟧ :=
  slice j (slice k (moved (C X) P (2+k+j)))

theorem coeff_view (P : ℕ → ℕ → R⟦X⟧⟦X⟧⟦X⟧⟦X⟧) (j k y : ℕ) :
    coeff y (view P j k) = coeff j (coeff k (coeff y (moved (C X) P (2+k+j)))) := by
  rw [view,slice_coeff,slice_coeff]

private theorem read_shift (c M : R) (A B : R⟦X⟧⟦X⟧) (j k : ℕ) :
    coeff j (coeff k ((C X * C (C M)^2 + X)*A - C (C c)*C X*B)) =
      (if j = 0 then 0 else M^2*coeff (j-1) (coeff k A)-c*coeff (j-1) (coeff k B)) +
      (if k = 0 then 0 else coeff j (coeff (k-1) A)) := by
  rw [← map_pow,← map_pow,add_mul,mul_assoc,mul_assoc (C (C c)),map_sub,map_add,
    coeff_C_mul,coeff_C_mul,coeff_C_mul,coeff_C_mul,map_sub,map_add,coeff_C_mul,
    add_sub_right_comm]
  congr 1
  · cases j with
    | zero =>
      rw [ite_eq_left rfl,coeff_zero_eq_constantCoeff_apply, map_mul,constantCoeff_X,
        zero_mul,coeff_zero_eq_constantCoeff_apply,map_mul,constantCoeff_X,zero_mul,mul_zero,
        sub_zero]
    | succ j =>
      rw [ite_eq_right (Nat.succ_ne_zero _), coeff_succ_X_mul, coeff_succ_X_mul,
        coeff_C_mul,Nat.succ_sub_one]
  · cases k with
    | zero =>
      rw [ite_eq_left rfl, coeff_zero_eq_constantCoeff_apply, map_mul, constantCoeff_X,
        zero_mul,map_zero]
    | succ k => rw [ite_eq_right (Nat.succ_ne_zero _),coeff_succ_X_mul,Nat.succ_sub_one]

theorem view_mulFront (P : ℕ → ℕ → R⟦X⟧⟦X⟧⟦X⟧⟦X⟧) (h : MoveCap P) (M B : R) (j k y : ℕ) :
    coeff (y+1) (view (mulFront (C (C M)) (C (C B)) (C X) X P) j k) =
      applyF (M-B) M (fun j k n => coeff n (view P j k)) j k y := by
  rw [coeff_view,coeff_moved_mulFront h,ite_eq_right (by omega),← map_sub,← map_sub,
    map_add,map_sub,coeff_C_mul,map_add,map_sub,coeff_C_mul,read_shift,← add_assoc,applyF]
  simp only [coeff_view]
  congr 1
  · by_cases hj : j = 0
    · rw [ite_eq_left hj,ite_eq_left hj]
    · rw [ite_eq_right hj,ite_eq_right hj,show 2+k+(j-1) = 2+k+j-1 by omega]
  · by_cases hk : k = 0
    · rw [ite_eq_left hk,ite_eq_left hk]
    · rw [ite_eq_right hk,ite_eq_right hk,show 2+(k-1)+j = 2+k+j-1 by omega]

end Turns.Reversal.ProjectionMoments.Pole.Explicit.Quadratic

