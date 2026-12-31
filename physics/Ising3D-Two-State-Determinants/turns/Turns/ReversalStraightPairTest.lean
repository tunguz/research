import Turns.ReversalStraightPairCut

/-! # Commuting the one-axis projection with coefficient extraction -/
noncomputable section
namespace Turns.Reversal.Straight.First.Face.Pair

open PowerSeries ProjectionMoments ProjectionMoments.Pole Pole.Explicit
open Turns.Projection.Jet RepeatDegree

variable {R : Type*} [CommRing R] [Algebra ℚ R] (ℓ q : R)

local notation "D" => family 1 0 0 ℓ 0 0 q

theorem project_eq :
    piece 1 0 0 ℓ 0 0 q 1 0 2 0 =
      output 1 0 (coeff 2 (transpose _ (logOf (core R (graded D))))) := by
  have he : logOf (core R (graded D)) = core R (logOf (graded D)) :=
    (log_map (sm (cut R)) _ (graded_constant D))
  rw [he]
  ext1 n
  rw [piece,coeff_transpose,projected,output,coeff_mk,coeff_transpose,output,coeff_mk,
    coeff_transpose,core,twice,sm,coeff_map,coeff_map,cut_test,
    coeff_zero_eq_constantCoeff_apply]

omit [Algebra ℚ R] in
theorem slice_simple {f : R⟦X⟧⟦X⟧} (h : Pole.Poly (f*(1-X))) (n : ℕ) :
    Pole.Poly (Turns.Projection.Mixed.slice n f * (1-X)) := by
  rw [← Turns.Projection.Mixed.slice_mul,map_sub,map_one,PowerSeries.map_X]
  exact h.slice n

end Turns.Reversal.Straight.First.Face.Pair
