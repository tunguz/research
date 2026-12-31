import Turns.ReversalMixedPhaseSplit
import Turns.ReversalMixedPhaseExplicitMap
import Turns.ReversalMixedPhaseExplicitTest
import Turns.ReversalMixedPhaseExplicitTensorOrder

/-!
# The two explicit variations of the mixed phase

This is a formal identity in the bond variable, prior to Laurent shifting.
The explicit ρ and a₀ variations contribute no double pole when P = 2.
-/
noncomputable section
namespace Turns.ReversalMixed.Phase.Explicit
open PowerSeries Turns.Reversal.ProjectionMoments
open Turns.Projection.Jet Turns.Projection.Mixed Turns.RepeatDegree Pole.Explicit

variable {R : Type*} [CommRing R]

theorem dr_one (B P Q : R) : dr B P Q 1 = P-2 := by
  unfold dr
  ring

theorem da_one (B P Q : R) : da B P Q 1 = -(1+2*B^2)*(P-2) := by
  unfold da
  ring

variable [Algebra ℚ R]

theorem explicit_piece (B P Q r : R) (j : ℕ) :
    slice 1 (piece 1 (C B) (C r) 0 (X*C P) X (X*C Q) 1 0 2 j) =
      -slice j (slice 1 (coeff 1 (Face.one.faceLog (RingHom.id (A R))
        (markedData B P Q r)))) := by
  ext1 n
  rw [slice_coeff,piece,coeff_transpose,Pole.projected,Pole.output,coeff_mk,
    coeff_transpose,← grade_log,coeff_map,map_neg,slice_coeff,slice_coeff,
    Face.faceLog,coeff_transpose,Face.push_coeff,Face.lower_coeff]
  exact test_two _ ((markedData B P Q r).log_bound n) j

theorem explicit_order (B P Q r : R) (j : ℕ) :
    slice 1 (piece 1 (C B) (C r) 0 (X*C P) X (X*C Q) 1 0 2 j) * (1-X)^2 =
      if j = 0 then C r * dr (C B) (C P) (C Q) X else
      if j = 1 then da (C B) (C P) (C Q) X else 0 := by
  rw [explicit_piece]
  exact active_order _ _ _ _ _

theorem br_eq (B P Q : R) :
    br B P Q * (1-X)^2 = dr (C B) (C P) (C Q) X := by
  have h : slice 1 (piece 1 (C (C B)) (C X) 0 (X*C (C P)) X (X*C (C Q)) 1 0 2 0) *
      PowerSeries.map C ((1-X)^2) =
      C X * PowerSeries.map C (dr (C B) (C P) (C Q) X) := by
    simpa [dr,map_ofNat] using explicit_order (C B) (C P) (C Q) X 0
  have ht := congrArg (slice 1) h
  have hx : slice 1 (C X : R⟦X⟧⟦X⟧) = 1 := by
    rw [slice,Face.transpose_CX,coeff_X,ite_eq_left rfl]
  rw [slice_mul,slice_mul,hx,one_mul] at ht
  exact ht

theorem ba_eq (B P Q : R) :
    ba B P Q * (1-X)^2 = da (C B) (C P) (C Q) X := by
  simpa [ba] using explicit_order B P Q 0 1

theorem ba_zero (B P Q : R) : constantCoeff (ba B P Q) = 0 := by
  have h := congrArg constantCoeff (ba_eq B P Q)
  simpa [da] using h

end Turns.ReversalMixed.Phase.Explicit
