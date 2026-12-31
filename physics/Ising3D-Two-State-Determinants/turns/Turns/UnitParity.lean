import Turns.WalkTrace

/-! # Vanishing moments of a nearest-neighbour walk

Every step interchanges the two parity classes of the cubic lattice. A walk of
length two returning to its start must use a reversal.
-/

namespace Turns.Unit
open Walk

variable {R : Type*} [CommRing R]

private theorem step_sum (u : Ray) :
    step u 0 + step u 1 + step u 2 = 1 ∨ step u 0 + step u 1 + step u 2 = -1 := by
  decide +revert

private theorem walks_parity (T : Blocks R) (n : ℕ) (i j : State) (p : Site)
    (h : (p 0 + p 1 + p 2 + n) % 2 = 1) : walks T n i j p = 0 := by
  induction n generalizing i p with
  | zero =>
    have hp : p ≠ 0 := by
      rintro rfl
      simp at h
    simp [walks, hp]
  | succ n ih =>
    rw [walks]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [ih k _ ?_, mul_zero]
    simp only [Pi.add_apply, Pi.neg_apply]
    rcases step_sum i.1 with hs | hs <;> omega

/-- Odd-length walks have zero constant term, independently of the blocks. -/
theorem moment_odd (T : Blocks R) (n : ℕ) (h : n % 2 = 1) : moment T n = 0 := by
  rw [moment_walks]
  exact Finset.sum_eq_zero fun i _ => walks_parity T n i i 0 (by simp; omega)

/-- With zero reversal block there are no nonzero two-step returns. -/
theorem moment_two (B : Blocks R) : moment (rule 1 0 B) 2 = 0 := by
  have backtrack : ∀ u v : Ray, -step v + (-step u + 0) = 0 → rev u = v ∧ u ≠ v := by
    decide +kernel
  rw [moment_walks]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [walks]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases h : -step k.1 + (-step i.1 + 0) = 0
  · obtain ⟨he, hn⟩ := backtrack _ _ h
    simp [rule, hn, he]
  · rw [walks]
    simp only [walks, h, and_false, ite_false, mul_zero, Finset.sum_const_zero]

end Turns.Unit
