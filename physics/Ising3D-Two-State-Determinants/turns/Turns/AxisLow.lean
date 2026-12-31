import Turns.AxisElimination

/-!
# Low orders of the axis-pair logarithm

These finite expansions verify the two closed forms used to eliminate the outside
multiplier and the sixth-order pivot. They allow the no-match implication to be
stated directly for the grouped logarithm in every even degree.
-/

namespace Turns.Axis

open MvPolynomial

variable {K : Type*} [Field K] [CharZero K]
variable {b : Pattern} {s : ℚ}

set_option maxHeartbeats 1000000 in
/-- At order four, the two patterns give -2(x²-2y) and -2(x²-y²+2z). -/
theorem groupedLog_fourth (b : Pattern) (hs : s = 1 ∨ s = -1) (v : Var → K) :
    aeval v (groupedLog b s 4) = aeval v (fourth b) := by
  cases b <;>
    simp [groupedLog, Finset.sum_range_succ, Nat.factorial, Nat.min_def] <;>
    simp [jointMoment, Finset.sum_range_succ] <;>
    simp [singleMoment, Nat.choose]
  all_goals
    rcases hs with rfl | rfl <;>
      norm_num [fourth, obstruction, orbitSum, powerTwo, powerThree] <;>
      ring

set_option maxHeartbeats 2000000 in
/-- The sixth-order pivot has coefficient -16s for z, or -4s for d². -/
theorem groupedLog_sixth (b : Pattern) (hs : s = 1 ∨ s = -1) (v : Var → K) :
    aeval v (groupedLog b s 6) = aeval v (axisLog b s 6) := by
  cases b <;>
    simp [groupedLog, Finset.sum_range_succ, Nat.factorial, Nat.min_def] <;>
    simp [jointMoment, Finset.sum_range_succ] <;>
    simp [singleMoment, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ, Nat.choose]
  all_goals
    rcases hs with rfl | rfl <;>
      norm_num [axisLog, sixthRest, pivotTerm, pivotScale, fourth, obstruction,
        orbitSum, powerTwo, powerThree] <;>
      ring

theorem groupedLog_eq_axisLog (b : Pattern) (hs : s = 1 ∨ s = -1)
    (v : Var → K) (n : ℕ) :
    aeval v (groupedLog b s n) = aeval v (axisLog b s n) := by
  by_cases h₄ : n = 4
  · subst n
    simpa [axisLog] using groupedLog_fourth b hs v
  by_cases h₆ : n = 6
  · subst n
    exact groupedLog_sixth b hs v
  simp [axisLog, h₄, h₆]

/-- Conditional only on the indicated ideal membership for this sign and pattern,
given the grouped coefficient formula and the pressure table. -/
theorem no_match_grouped {N D : ℕ} (hs : s = 1 ∨ s = -1) (hN : 6 ≤ N)
    (hc : Certificate b s N D) (v : Var → K) (hv : v .H = 1) (ℓ : K)
    (he : ∀ n : ℕ, 4 ≤ n → n ≤ N → Even n →
      2 * ℓ * aeval v (groupedLog b s n) = (axisPressure n : K)) : False := by
  have hs' : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  apply no_match_of_certificate hs' hN hc (v := v) (ℓ := ℓ)
  refine ⟨hv, fun n hl hu hn => ?_⟩
  rw [← groupedLog_eq_axisLog b hs]
  exact he n hl hu hn

end Turns.Axis
