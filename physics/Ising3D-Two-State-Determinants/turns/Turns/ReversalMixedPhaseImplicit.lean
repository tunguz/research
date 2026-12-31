import Turns.ReversalMixedPhaseTwistScore
import Turns.ReversalMixedPhaseMoment

/-!
# Recovering the first implicit variation from the full tensor logarithm

There is an active first moment and one first moment on each inactive
axis. Clearing a cube of the denominator allows arbitrary P.
-/
noncomputable section
namespace Turns.ReversalMixed.Phase
open PowerSeries Turns.Reversal.ProjectionMoments Turns.Projection.Jet
open Pole.Explicit Turns.RepeatDegree Turns.Projection.Mixed

variable {R : Type*} [CommRing R]

def implicitNumerator (B P E Q y : R) :=
  -(P*y-2*E*y^2)*(1-y)^2 - 2*slot B P E Q y

variable [Algebra ℚ R]

theorem implicit_piece (B P E Q : R) :
    piece 1 B 0 0 P E Q 1 1 1 0 =
      piece 1 B 0 0 P E Q 1 0 1 0 -
      scored (FaceTwist.left R) B P E Q - scored (FaceTwist.right R) B P E Q := by
  ext1 n
  rw [map_sub,map_sub,scored_coeff,scored_coeff,piece_coeff,
    active_one (((Pole.graded_good _).log (Pole.graded_constant _)) n 1)]
  rw [piece,coeff_transpose,Pole.projected,Pole.output,coeff_mk,coeff_transpose,
    coeff_zero_eq_constantCoeff_apply]
  exact first_moment _ (((Pole.graded_good _).log (Pole.graded_constant _)) n 1)
    (fixed 1 B P E Q n 1)

theorem implicit_cleared (B P E Q : R) :
    piece 1 B 0 0 P E Q 1 1 1 0 * (1-X)^3 =
      implicitNumerator (C B) (C P) (C E) (C Q) X := by
  have h := linear_coeff 1 B P E Q
  rw [← origin_one,origin,show (2:R)=1+1 by norm_num] at h
  simp only [Decay.PoleGroup.factor,Polynomial.coe_neg,Polynomial.coe_sub,
    Polynomial.coe_one,Polynomial.coe_add,Polynomial.coe_mul,Polynomial.coe_C,Polynomial.coe_X,
    Polynomial.coe_pow,map_one,one_mul,map_mul,map_add] at h
  rw [implicit_piece,sub_mul,sub_mul,scored_eq _ _ _ _ _ (Or.inl rfl),
    scored_eq _ _ _ _ _ (Or.inr rfl),implicitNumerator]
  linear_combination (1-X)^2*h

theorem implicit_slice (B P Q : R) :
    slice 1 (piece 1 (C B) 0 0 (X*C P) X (X*C Q) 1 1 1 0) * (1-X)^3 =
      implicitNumerator (C B) (C P) 1 (C Q) X := by
  rw [← slice_mul]
  have he : PowerSeries.map (C : R →+* R⟦X⟧) ((1-X)^3) = (1-X)^3 := by simp
  rw [he,implicit_cleared]
  refine Eq.trans ?_ (slice_pure _ 1)
  congr 1
  have hs : slot (C (C B)) (C (X*C P)) (C X) (C (X*C Q)) X =
      C X * slot (C (C B)) (C (C P)) 1 (C (C Q)) X := by
    simpa only [map_mul,mul_one] using
      linearSlot (C (C B)) (C (C P)) (C (C Q)) 1 X (C X)
  rw [implicitNumerator,hs]
  simp only [implicitNumerator,slot,c,map_mul,map_add,map_sub,map_one,map_ofNat,
    map_pow,map_neg,map_X,map_C]
  ring

end Turns.ReversalMixed.Phase
