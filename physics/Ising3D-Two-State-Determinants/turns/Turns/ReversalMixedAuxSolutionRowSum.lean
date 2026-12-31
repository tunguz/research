import Turns.ReversalMixedAuxSolutionRow
import Turns.ReversalMixedAuxSolutionRowGrade
import Turns.ReversalMixedAuxSolutionDiag

/-!
# Specializing both small parameters on a formal ray

A single homogeneous slice of the projected logarithm agrees with the
weighted antidiagonal of the true coefficient rows, in every thermal
degree. The proof uses only ring maps and finite coefficient extraction.
-/

noncomputable section
namespace Turns.ReversalMixed.Axis
open PowerSeries Turns.RepeatDegree Projection.Jet.Face
open CandidateFactors Finset Projection.Mixed
open AddMonoidAlgebra (single)
variable {R : Type*} [CommRing R]

def along (e b : R) : R⟦X⟧⟦X⟧ →+* R⟦X⟧ :=
  (diag R).comp ((transpose R).comp ((rescale (C e)).comp (PowerSeries.map (rescale b))))

theorem along_coeff (e b : R) (F : R⟦X⟧⟦X⟧) (v : ℕ) :
    coeff v (along e b F) =
      ∑ ij ∈ antidiagonal v, e^ij.1 * b^ij.2 * coeff ij.2 (coeff ij.1 F) := by
  simp only [along,RingHom.comp_apply,diag_coeff,coeff_transpose,coeff_rescale,
    ← map_pow C,coeff_C_mul,coeff_map,mul_assoc]

private theorem rescale_C (u v : R) : rescale u (C v) = C v := by
  ext1 n
  rw [coeff_rescale,coeff_C]
  split
  · subst n; simp
  · simp

theorem along_X (e b : R) : along e b X = X*C e := by
  simp only [along,RingHom.comp_apply,map_X,rescale_X,map_mul,transpose_X,
    transpose_CC,diag_C]
  ring

theorem along_CX (e b : R) : along e b (C X) = X*C b := by
  simp only [along,RingHom.comp_apply,map_C,rescale_X,rescale_C,map_mul,
    transpose_CC,transpose_CX,diag_C,diag_X]
  ring

theorem along_CC (e b x : R) : along e b (C (C x)) = C x := by
  simp only [along,RingHom.comp_apply,map_C,rescale_C,transpose_CC,diag_C]

variable [Algebra ℚ R]

set_option maxHeartbeats 750000

theorem row_axis_unmarked (B P Q : R) (a l n : ℕ) :
    coeff n (row 1 B P 1 Q 1 (a,l,0)) =
      coeff l (coeff a (project (coeff n (logOf (baseTensor B P Q))))) := by
  rw [row_axis,← grade_tensor,log_map (gradePhase R) _ (baseTensor_constant B P Q),coeff_map,
    project_grade,tag_coeff]

theorem axis_graded (B P Q e b : R) (v n : ℕ) :
    ∑ ij ∈ antidiagonal v, e^ij.1 * b^ij.2 * coeff n (row 1 B P 1 Q 1 (ij.1,ij.2,0)) =
      coeff v (project (coeff n (logOf (flat (X*C e) (C B) (X*C b) (C P) (C Q))))) := by
  simp_rw [row_axis_unmarked]
  rw [← along_coeff,project_map_ring,← coeff_map,← log_map _ _ (baseTensor_constant B P Q)]
  have h : baseTensor B P Q = flat X (C (C B)) (C X) (C (C P)) (C (C Q)) := rfl
  rw [h,flat_map,along_X,along_CC,along_CX,along_CC,along_CC]

end Turns.ReversalMixed.Axis
