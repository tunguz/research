import Turns.ReversalMixedPhaseSplit
import Turns.ReversalMixedPhaseTwistPrincipal
import Turns.ReversalMixedMatch

/-!
# Principal coefficient of the mixed variation

Reassemble the three thermal series before reading a principal part. The
polynomial numerator is integral, so lifting the primitive through the
coefficient embedding suffices. This avoids integration after reduction.
-/
noncomputable section
namespace Turns.ReversalMixed.Phase
open PowerSeries Turns.Reversal.ProjectionMoments Turns.Projection.Mixed
open Reversal.Poles Decay.PoleGroup

variable {R K : Type*} [CommRing R]

def numerator (B P Q y : R) :=
  y*Explicit.dr B P Q y*(1-y) + Explicit.da B P Q y*(1-y) +
    implicitNumerator B P 1 Q y

theorem assemble [Algebra ℚ R] (B P Q : R)
    (hr : br B P Q * (1-X)^2 = Explicit.dr (C B) (C P) (C Q) X)
    (ha : ba B P Q * (1-X)^2 = Explicit.da (C B) (C P) (C Q) X) :
    X * row 1 B P 1 Q 1 (1,0,1) * (1-X)^3 = numerator (C B) (C P) (C Q) X := by
  have hi : bi B P Q * (1-X)^3 = implicitNumerator (C B) (C P) 1 (C Q) X :=
    implicit_slice B P Q
  have hc : constantCoeff (ba B P Q) = 0 := by
    simpa [Explicit.da] using congrArg constantCoeff ha
  have hd : constantCoeff (bi B P Q) = 0 := by
    simpa [implicitNumerator,slot,c] using congrArg constantCoeff hi
  rw [row_shift _ _ _ hc hd,numerator]
  linear_combination X*(1-X)*hr + (1-X)*ha + hi

theorem numerator_map {S : Type*} [CommRing S] (φ : R →+* S) (B P Q y : R) :
    φ (numerator B P Q y) = numerator (φ B) (φ P) (φ Q) (φ y) := by
  simp only [numerator,Explicit.dr,Explicit.da,implicitNumerator,slot,c,map_mul,map_one,
    map_add,map_neg,map_sub,map_pow,map_ofNat]

theorem lift [Field K] [CharZero K] (φ : R →+* K) (hinj : Function.Injective φ)
    (B P Q : R) (h : X * row 1 (φ B) (φ P) 1 (φ Q) 1 (1,0,1) * (1-X)^3 =
      numerator (C (φ B)) (C (φ P)) (C (φ Q)) X) :
    ∃ f : R⟦X⟧, X*f*(1-X)^3 = numerator (C B) (C P) (C Q) X ∧
      liftRow φ 1 B P 1 Q 1 (1,0,1) = X * derivative f := by
  have hu : IsUnit ((1-X : R⟦X⟧)^3) := isUnit_iff_constantCoeff.mpr (by simp)
  obtain ⟨u,hu'⟩ := hu.exists_left_inv
  have hd : X ∣ numerator (C B) (C P) (C Q) X := by
    rw [X_dvd_iff,numerator_map,constantCoeff_X]
    simp [numerator,Explicit.da,implicitNumerator,slot,c]
  obtain ⟨g,hg⟩ := hd
  have he : X*(g*u)*(1-X)^3 = numerator (C B) (C P) (C Q) X := by
    rw [mul_assoc,mul_assoc,hu',mul_one,hg]
  refine ⟨g*u,he,?_⟩
  apply PowerSeries.map_injective φ hinj
  have hmap (v : R⟦X⟧) :
      PowerSeries.map φ (X * derivative v) = X * derivative (PowerSeries.map φ v) := by
    rw [map_mul,map_X]
    congr 1
    ext1 n
    rw [coeff_map,coeff_derivative,coeff_derivative,coeff_map,map_mul,map_add,map_natCast,map_one]
  rw [liftRow_map,hmap,thermal,eRow,map_one]
  congr 2
  apply X_mul_cancel
  have hv := hu.map (PowerSeries.map φ)
  simp only [map_pow,map_sub,map_one,map_X] at hv
  apply hv.mul_right_cancel
  rw [h]
  simpa only [numerator_map,map_C,map_mul,map_sub,map_pow,map_X,map_one]
    using congrArg (PowerSeries.map φ) he.symm

end Turns.ReversalMixed.Phase
