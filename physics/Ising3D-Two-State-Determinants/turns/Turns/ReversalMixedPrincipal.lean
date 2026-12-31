import Turns.ReversalMixedSampling
import Turns.ReversalMixedMatchSolution
import Turns.ReversalMixedMatchInterpolation
import Turns.ReversalMixedCandidateSolution
import Turns.ReversalMixedAuxSolution
import Turns.ReversalPolesScalar

/-!
# The principal equations and their comparison points

The two branches are evaluated by a single small-parameter lift.
The auxiliary solution is taken at fixed Q, B. Simultaneous finite
interpolation then supplies the raw equations at every precision.
-/
noncomputable section
namespace Turns.ReversalMixed
open Reversal.Poles

variable {K : Type*} [NormedField K] [CharZero K] [IsUltrametricDist K] [CompleteSpace K]
  {c : ℚ}

theorem principalInput (x : RepeatScaled c K) (h₃ : ‖(3:K)‖ < 1) :
    PrincipalInput x := by
  intro μ u P Q hμ hmb hp hq hP hQ hne hu he
  have hμ₀ : μ ≠ 0 := fun h => by simp [h] at hμ
  have hn := mul_ne_zero (pow_ne_zero 2 hμ₀) hne
  have hE : residue (μ^2*x.E) = 0 := by rw [map_mul,x.e_eq,mul_zero]
  have hr : residue (x.ρ*x.M) = 0 := by rw [map_mul,x.rho_small,zero_mul]
  have hl : residue (μ*l x) = 0 := by simp [l,x.i_eq,x.rho_small]
  have hB : residue (μ*x.B) = 1 := by rw [map_mul,← hmb,← map_mul,hμ,map_one]
  apply Implicit.sample h₃ (Match.interpolation h₃) hE hr hl hu hP hQ hB
  · exact Match.solution h₃ μ hμ hmb hp hq hne (fun y => leadingInput y h₃)
  · intro x' z hx hz
    exact Implicit.axisSolution h₃ _ _ x' z hE hl hx hz hn
  · intro j p' q' b hc
    exact Match.candidate_solution h₃ hu he hn hE hr hl hc

end Turns.ReversalMixed
