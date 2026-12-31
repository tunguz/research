import Turns.ReversalMixedAuxSolutionRowSum

/-! # All coefficients of the moving scalar solution on the axis -/

noncomputable section
namespace Turns.ReversalMixed.Axis
open PowerSeries Turns.RepeatDegree CandidateFactors Finset Projection.Mixed
variable {R : Type*} [CommRing R] [Algebra ℚ R]

theorem axis_specialized (B Q e b : R) (P : R⟦X⟧) (N n : ℕ) :
    ∑ v ∈ range (N+1), ∑ ij ∈ antidiagonal v,
      e^ij.1 * b^ij.2 * coeff (N-v) (coeff n (row 1 (C B) P 1 (C Q) 1 (ij.1,ij.2,0))) =
      coeff N (project (coeff n (logOf (flat (X*C e) (C B) (X*C b) P (C Q))))) := by
  rw [← diag_flat,diag_coeff,← Finset.Nat.sum_antidiagonal_swap,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply sum_congr rfl
  intro v _
  rw [← axis_graded,map_sum]
  apply sum_congr rfl
  intro ij _
  rw [← map_pow C,← map_pow C,← map_mul C,coeff_C_mul]
  rfl

end Turns.ReversalMixed.Axis
