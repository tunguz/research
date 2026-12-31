import Turns.ReversalMixedAxisThirdResidual
import Turns.ReversalMixedAxisThirdTensor

/-!
# The unprojected three-active row of the graded logarithm

All equalities are between entire formal series in the thermal variable.
Only the perturbation degree is fixed at three.
-/
noncomputable section
namespace Turns.ReversalMixed.Third
open PowerSeries Reversal.ProjectionMoments Turns.RepeatDegree Projection.Jet
variable {R : Type*} [CommRing R]

def weight (d a b c : R) (m : Mask) :=
  3 * (m.s₃ R*c)*d^2 - 3*(m.s₁ R*a)*(m.s₂ R*b)*d + (m.s₁ R*a)^3

theorem masked {F : Mask → R⟦X⟧} {d a b c : R}
    (hd : ∀ m : Mask, d⁄dX (F m)*m.series d a b c = d⁄dX (m.series d a b c)) (m : Mask) :
    3 * coeff 3 (F m) * d^3 = weight d a b c m := by
  have h := residual (hd m)
  unfold weight
  simp only [Mask.series, map_add, coeff_C_mul, coeff_X, coeff_X_pow, coeff_C] at h
  simp only [map_mul,map_pow,constantCoeff_X,constantCoeff_C] at h
  norm_num at h
  exact h

theorem weight_alternating (d a b c : R) :
    alternating (weight d a b c) = 3 * -(c*d^2-3*a*b*d+2*a^3) := by
  simp [alternating,weight,Mask.s₁,Mask.s₂,Mask.s₃,Mask.slope]
  ring

variable [Algebra ℚ R] (M B P E t : R)

theorem origin_mask :
    Pole.Explicit.nonnegative M B 0 0 P E (P*t) 3 3 =
      alternating (fun m => coeff 3 (m.logarithm M B P E t)) := by
  rw [origin]
  ext1 n
  rw [piece_coeff,mask_active (((Pole.graded_good _).log (Pole.graded_constant _)) n 3)]
  simp only [alternating,Mask.logarithm,map_add,map_sub,map_neg,coeff_transpose,
    Mask.push_coeff,Mask.lower_coeff]

theorem origin_cubic :
    Pole.Explicit.nonnegative M B 0 0 P E (P*t) 3 3 * r M B ^ 3 =
      C P^3 * -(N t*r M B^2 - 3*A M B t*D M B t*r M B + 2*A M B t^3) := by
  let F := fun m : Mask => m.logarithm M B P E t
  have he := alternate_three (z := fun m => coeff 3 (F m)) <|
    masked (F := F) (d := r M B) (a := C P*A M B t) (b := C P^2*D M B t)
      (c := C P^3*N t) (fun m => m.derivative M B P E t)
  rw [weight_alternating] at he
  rw [origin_mask]
  have hu : IsUnit (3:R⟦X⟧) := by
    simpa only [map_ofNat] using (algebraMap ℚ R⟦X⟧).isUnit_map
      (isUnit_iff_ne_zero.mpr (by norm_num : (3:ℚ) ≠ 0))
  apply hu.mul_left_cancel
  unfold F at he
  linear_combination he

open Turns.Projection.Mixed

theorem row_formula : Formula M B t (row M B 1 E t 3 (3,0,0)) := by
  have hrow := origin_cubic (C M) (C B) (X : R⟦X⟧) (X*C E) (C t)
  have hr : PowerSeries.map C (r M B^3) = r (C M) (C B)^3 := by
    simp only [r, K, f, map_mul,map_add,map_sub,map_pow,map_C,map_X,map_one,map_ofNat]
  have hn : -(N (C t)*r (C M) (C B)^2 - 3*A (C M) (C B) (C t)*D (C M) (C B) (C t)*r (C M) (C B)
      + 2*A (C M) (C B) (C t)^3) = PowerSeries.map C (-(N t*r M B^2 -
        3*A M B t*D M B t*r M B + 2*A M B t^3)) := by
    simp only [N,r,A,D,h,g,K,f,map_mul,map_add,map_sub,map_pow,map_C,map_X,map_one,map_ofNat,map_neg]
  rw [Formula, Projection.Mixed.pure, map_one, mul_one, ← slice_mul, hr, hrow, hn, slice_pure]

end Turns.ReversalMixed.Third
