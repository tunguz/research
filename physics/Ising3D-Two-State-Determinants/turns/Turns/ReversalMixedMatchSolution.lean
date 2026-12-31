import Turns.ReversalMixedMatchEvaluation
import Turns.ReversalMixedMatchNormalize

/-!
# An actual solution gives the three vanishing mixed sums

Take the common amplitude equal to the scaled determinant of V. The
second normalized coordinate is then exactly one.
-/
noncomputable section
namespace Turns.ReversalMixed.Match
open Reversal.Poles

variable {K : Type*} [NormedField K] [IsUltrametricDist K] [CharZero K] [CompleteSpace K]
  {c : ℚ} {x : RepeatScaled c K} {P Q : integers K}

theorem solution (h₃ : ‖(3:K)‖ < 1) (μ : integers K) (hμ : μ*x.M=1)
    (hmb : residue x.M = residue x.B)
    (hp : (μ^2*x.E)*P = μ*p x) (hq : (μ^2*x.E)*Q = μ*q x) (hne : x.E ≠ 0)
    (hi : ∀ y : RepeatScaled c K, LeadingInput y) :
    Implicit.Solution (readings K h₃) (μ^2*x.E) (x.ρ*x.M) (μ*l x) (Q-1) (P-2) (μ*x.B-1) := by
  let y := normalize x μ hμ
  have hb : residue y.B = 1 := by
    change residue (μ*x.B) = 1
    rw [map_mul,← hmb,← map_mul,hμ,map_one]
  have hn : y.E ≠ 0 := mul_ne_zero (pow_ne_zero _ (left_ne_zero_of_mul_eq_one hμ)) hne
  have hp' : p y = y.E*P := (normalize_p x μ hμ).trans hp.symm
  have hq' : q y = y.E*Q := (normalize_q x μ hμ).trans hq.symm
  obtain ⟨D⟩ := hi y (hb.symm ▸ one_ne_zero) y.E P 1 Q hn y.e_eq hp' (mul_one _).symm hq'
    (Or.inr (Or.inl (by rw [map_one]; exact one_ne_zero)))
  rw [← normalize_l x μ hμ]
  exact actual h₃ D rfl hb hn

end Turns.ReversalMixed.Match
