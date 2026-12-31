import Turns.ReversalProjectionFaceLog
import Turns.ReversalStraightFirstFaceSimple

/-!
# A simple pole for the second logarithmic coefficient

When the first coefficient vanishes, the second logarithmic coefficient
times the constant row equals the second coefficient itself. Division by
the active factor preserves the negative degree bound coefficientwise.
-/
noncomputable section
namespace Turns.Reversal.Straight.First.Face
open PowerSeries ProjectionMoments ProjectionMoments.Pole RepeatDegree
variable {R : Type*} [CommRing R]

private theorem active_div_bound {P S : PS R} (h : P * L₀ R 0 = S)
    (hs : Bound 1 S) : Bound 1 P := by
  have he : P = S + P*C (1 - V 0)*X := by
    rw [← h,L₀,map_sub,map_one]
    ring
  intro n
  induction n with
  | zero =>
    rw [he,map_add,coeff_zero_eq_constantCoeff_apply (φ := _*X),
      map_mul,constantCoeff_X,mul_zero,add_zero]
    exact hs 0
  | succ n ih =>
    rw [he,map_add,coeff_succ_mul_X,coeff_mul_C]
    exact (hs _).add (ih.mul (bounded_sub bounded_one (vc _)))

theorem second_log_simple [Algebra ℚ R] {f : Double (PowerSeries R)}
    (hc : constantCoeff f = 1) (h0 : constantCoeff (transpose _ f) = L₀ R 0)
    (h1 : coeff 1 (transpose _ f) = 0) (h2 : Bound 1 (coeff 2 (transpose _ f)))
    (hp : Pole.Poly (coeff 2 (transpose _ f))) :
    Pole.Poly (output 1 0 (coeff 2 (transpose _ (logOf f))) * (1-X)) := by
  let P := coeff 2 (transpose _ (logOf f))
  have he : P * L₀ R 0 = coeff 2 (transpose _ f) := by
    have h := (Turns.Projection.Jet.Face.rows
      (Turns.Projection.Jet.Face.transpose_derivative f hc)).2
    rw [h0,h1,zero_pow (by decide : (2:ℕ) ≠ 0),sub_zero] at h
    have ht : IsUnit (2 : PS R) := by
      simpa only [map_ofNat] using
        (isUnit_iff_ne_zero.mpr (show (2:ℚ) ≠ 0 by norm_num)).map (algebraMap ℚ (PS R))
    have hl : IsUnit (L₀ R 0) := by
      apply isUnit_iff_constantCoeff.mpr
      simp [L₀]
    apply ht.mul_left_cancel
    apply hl.mul_right_cancel
    rw [← mul_assoc]
    simpa only [P,pow_two,mul_assoc] using h
  have hP := active_div_bound he h2
  have ha := active_clear (r := 0) (hP.mul Safe.Y.bound)
  have eq : P * (1-X) = coeff 2 (transpose _ f) - P*X*C (V 0) := by
    rw [← he,L₀]
    ring
  change Pole.Poly (output 1 0 P * (1-X))
  rw [← output_scalar,map_sub,map_one,PowerSeries.map_X,eq,output_sub,ha,sub_zero]
  exact hp.output 1 0

end Turns.Reversal.Straight.First.Face
