import Turns.ReversalStraightGrowthLog
import Turns.ReversalStraightActive

/-! # From the signed Laurent window to the four limiting torus factors -/

noncomputable section
namespace Turns.Reversal.Straight.Infinity.Jet
open PowerSeries Boundary LaurentNorm Finset ProjectionMoments

variable {A : Type*} [CommRing A]

theorem axes_origin (f : Series (Active.P A)) (hf : constantCoeff f = 1) (m n : ℕ) :
    active (Active.w A) (Active.z A) (coeff n (V (change Active.phases f))) m =
      coeff n (Active.projectedAxes m f) := by
  rw [← map_V _ hf,coeff_map,Active.projectedAxes,coeff_mk]
  rfl

theorem log_axes [Algebra ℚ A]
    (f : Series (Active.P A)) (hf : constantCoeff f = 1) (m : ℕ) {n N : ℕ} (hN : n ≤ N) :
    active (Active.w A) (Active.z A) ((n:Phases A) * origin n
      (∑ j ∈ range N, constantPhase (Phases A) (C (algebraMap ℚ (Phases A) (-1 / (j+1 : ℚ)))) *
        (1 - change Active.phases f)^(j+1))) m = coeff n (Active.projectedAxes m f) := by
  rw [log_origin _ (change_one _ hf) hN,axes_origin f hf]

variable (r D E c : A)

def polyAxes : ℕ → Series (Active.P A)
  | 0 => change MvPolynomial.C (T0 r D E c)
  | 1 => Active.one r D E c
  | 2 => Active.two r D E c
  | _ => Active.three r D E c

theorem polyAxes_one (m : ℕ) : constantCoeff (polyAxes r D E c m) = 1 := by
  match m with
  | 0 => exact change_one _ (by simp [T0_eq])
  | 1 => simp [polyAxes,Active.one,T1_eq]
  | 2 => simp [polyAxes,Active.two,T2_eq]
  | n+3 => simp [polyAxes,Active.three,T3_eq]

theorem no_axes : Active.projectedAxes 0 (polyAxes r D E c 0) = V (T0 r D E c) := by
  ext n
  have h : constantCoeff (T0 r D E c) = 1 := by simp [T0_eq]
  rw [Active.projectedAxes,coeff_mk,Active.atAxes_zero,polyAxes,← map_V _ h,coeff_map]
  simp [Active.ev]

theorem axes_signed (n : ℕ) :
    ∑ m ∈ range 4, ((Nat.choose 3 m * 2^m : ℕ) : A) *
      coeff n (Active.projectedAxes m (polyAxes r D E c m)) =
      coeff n (signed r D E c) := by
  rw [← Active.exposed_eq,Active.exposed]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,no_axes,zero_add,map_add,
    show Nat.choose 3 0 = 1 by decide,show Nat.choose 3 1 = 3 by decide,
    show Nat.choose 3 2 = 3 by decide,show Nat.choose 3 3 = 1 by decide]
  norm_num [polyAxes,coeff_ofNat_mul]

end Turns.Reversal.Straight.Infinity.Jet
