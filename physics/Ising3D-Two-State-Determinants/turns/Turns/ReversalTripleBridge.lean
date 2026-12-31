import Turns.ReversalTripleWalk
import Turns.ReversalTripleEval

/-! # The finite table evaluates the actual moment on the repeated-root locus -/

noncomputable section
namespace Turns.ReversalTriple.Exact
open Walk MvPolynomial

variable {K : Type*} [Field K] [CharZero K]

theorem order_bounds {n : ℕ} (hn : n ∈ orders) : 1 ≤ n ∧ n ≤ 12 := by
  simp [orders] at hn
  omega

/-- Each one of the five explicit forms evaluates to the genuine trace polynomial. -/
theorem evaluated (x U V : K) (n : ℕ) (hn : n ∈ orders) :
    eval₂ (Int.castRingHom K) (residual x U V) (Reversal.T n) = row x U V n := by
  have h := run_eq x U V n hn
  obtain ⟨h₁,h₂⟩ := order_bounds hn
  rw [run_eq_root _ _ _ _ h₁ h₂, transfer] at h
  change (walkBlock _ n Reversal.start Reversal.start 0).trace = _ at h
  rw [Reversal.rooted_eq, doubled_eval] at h
  exact mul_left_cancel₀ (pow_ne_zero _ (by norm_num : (2:K) ≠ 0)) h

end Turns.ReversalTriple.Exact
