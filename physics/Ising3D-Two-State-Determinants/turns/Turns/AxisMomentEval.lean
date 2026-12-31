import Turns.AxisMoments

/-!
# Computable uniform-axis moments

Evaluate the finite moment recurrence on its support, using natural numbers
for the positive sign and integers for the negative sign.  Each evaluator
is compared with the same rational constant-term formula.
-/

namespace Turns.Axis

open Finset

private def intervalSum {A : Type} [AddCommMonoid A] (lo hi : ℕ) (f : ℕ → A) : A :=
  Nat.rec 0 (fun i acc => acc + f (lo+i)) (hi-lo)

private theorem intervalSum_eq {A : Type} [AddCommMonoid A] (lo hi : ℕ) (f : ℕ → A) :
    intervalSum lo hi f = ∑ i ∈ Ico lo hi, f i := by
  have h (k : ℕ) :
      Nat.rec (motive := fun _ => A) 0 (fun i acc => acc + f (lo+i)) k =
        ∑ i ∈ Ico lo (lo+k), f i := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [← Nat.add_assoc, sum_Ico_succ_top (by omega), ← ih]
  rw [intervalSum, h]
  by_cases he : lo ≤ hi
  · rw [Nat.add_sub_of_le he]
  · simp [Nat.sub_eq_zero_of_le (by omega : hi ≤ lo), Ico_eq_empty_of_le (by omega : hi ≤ lo)]

/-- Factorial quotient avoids building the Pascal recursion tree. -/
private def binom (n r : ℕ) : ℕ :=
  if r ≤ n then n.factorial / (r.factorial * (n-r).factorial) else 0

private theorem binom_eq (n r : ℕ) : binom n r = n.choose r := by
  rw [binom]
  split
  · exact (Nat.choose_eq_factorial_div_factorial ‹_›).symm
  · exact (Nat.choose_eq_zero_of_lt (by omega)).symm

private def singleEval {A : Type} [CommSemiring A] (s : A) (k j : ℕ) : A :=
  if j = 0 then if k = 0 then 1 else 0
  else if k = 2 then s * 2
  else intervalSum (max 1 (k-j)) (min k (j+1)) fun r =>
    s ^ (k-r) * ((binom k r * binom (j-1) (r-1) * binom (j-1) (k-r-1) : ℕ) : A)

private theorem singleEval_eq {A : Type} [CommSemiring A] (φ : A →+* ℚ)
    (s : A) (k j : ℕ) :
    φ (singleEval s k j) = singleMoment (φ s) k j := by
  by_cases hj : j = 0
  · by_cases hk : k = 0 <;> simp [singleEval, singleMoment, hj, hk]
  by_cases hk : k = 2
  · have h : Ico 1 2 = ({1} : Finset ℕ) := Nat.Ico_succ_singleton 1
    simp [singleEval, singleMoment, hj, hk, h, map_ofNat]
  simp only [singleEval, hj, hk, ↓reduceIte, intervalSum_eq, map_sum, singleMoment]
  rw [← sum_subset (Ico_subset_Ico (le_max_left 1 (k-j)) (min_le_left k (j+1)))]
  · apply sum_congr rfl
    intro r _
    simp [map_mul, binom_eq, mul_assoc]
  · intro r hr hout
    simp only [mem_Ico] at hr hout
    rcases (show j-1 < r-1 ∨ j-1 < k-r-1 by omega) with h | h <;>
      simp [Nat.choose_eq_zero_of_lt h]

private def momentEval {A : Type} [CommSemiring A] (s : A) (k₁ k₂ k₃ j : ℕ) : A :=
  intervalSum ((k₁+1)/2) (j+1 - ((k₂+1)/2 + (k₃+1)/2)) fun i =>
    singleEval s k₁ i *
      intervalSum ((k₂+1)/2) (j-i+1 - (k₃+1)/2) fun l =>
        singleEval s k₂ l * singleEval s k₃ (j-i-l)

private theorem momentEval_eq {A : Type} [CommSemiring A] (φ : A →+* ℚ)
    (s : A) (k₁ k₂ k₃ j : ℕ) :
    φ (momentEval s k₁ k₂ k₃ j) = jointMoment .uniform (φ s) k₁ k₂ k₃ j := by
  rw [jointMoment_truncated]
  simp only [momentEval, intervalSum_eq, map_sum, map_mul, singleEval_eq, ↓reduceIte]
  rw [← sum_subset (Ico_subset_Ico le_rfl (Nat.sub_le (j+1) ((k₂+1)/2 + (k₃+1)/2)))]
  · apply sum_congr rfl
    intro i _
    congr 1
    refine sum_subset (Ico_subset_Ico le_rfl (Nat.sub_le _ _)) ?_
    intro l hl hout
    simp only [mem_Ico] at hl hout
    rw [singleMoment_short _ (show 2*(j-i-l) < k₃ by omega), mul_zero]
  · intro i hi hout
    simp only [mem_Ico] at hi hout
    rw [sum_eq_zero, mul_zero]
    intro l hl
    simp only [mem_Ico] at hl
    rw [singleMoment_short _ (show 2*(j-i-l) < k₃ by omega), mul_zero]

private theorem zero_factor (s : ℚ) (k₁ k₂ k₃ j : ℕ)
    (h : (∀ i, singleMoment s k₁ i = 0) ∨ (∀ i, singleMoment s k₂ i = 0) ∨
         (∀ i, singleMoment s k₃ i = 0)) :
    jointMoment .uniform s k₁ k₂ k₃ j = 0 := by
  rcases h with hz | hz | hz <;> simp [jointMoment, hz]

private theorem odd_factor (k : ℕ) (h : k % 2 = 1) (i : ℕ) :
    singleMoment (-1) k i = 0 := by
  rw [show k = 2*(k/2)+1 by omega, singleMoment_antisymmetric]

/-- Computable replacement for the uniform three-axis moment. Skip single
runs for either sign, and odd powers of the antisymmetric ray pair. -/
def fastMoment (s : ℚ) (k₁ k₂ k₃ j : ℕ) : ℚ :=
  if k₁ = 1 ∨ k₂ = 1 ∨ k₃ = 1 then 0
  else if s = 1 then ↑(momentEval (1 : ℕ) k₁ k₂ k₃ j)
  else if s = -1 then
    if k₁ % 2 = 1 ∨ k₂ % 2 = 1 ∨ k₃ % 2 = 1 then 0
    else ↑(momentEval (-1 : ℤ) k₁ k₂ k₃ j)
  else momentEval s k₁ k₂ k₃ j

theorem fastMoment_eq (s : ℚ) (k₁ k₂ k₃ j : ℕ) :
    fastMoment s k₁ k₂ k₃ j = jointMoment .uniform s k₁ k₂ k₃ j := by
  unfold fastMoment
  split
  · symm
    apply zero_factor
    rcases ‹k₁ = 1 ∨ k₂ = 1 ∨ k₃ = 1› with hk | hk | hk <;> simp [hk, singleMoment]
  split
  · subst s
    simpa using momentEval_eq (Nat.castRingHom ℚ) 1 k₁ k₂ k₃ j
  split
  · subst s
    split
    · symm
      apply zero_factor
      rcases ‹k₁ % 2 = 1 ∨ k₂ % 2 = 1 ∨ k₃ % 2 = 1› with hk | hk | hk
      · exact .inl (odd_factor _ hk)
      · exact .inr (.inl (odd_factor _ hk))
      · exact .inr (.inr (odd_factor _ hk))
    simpa using momentEval_eq (Int.castRingHom ℚ) (-1) k₁ k₂ k₃ j
  exact momentEval_eq (RingHom.id ℚ) s k₁ k₂ k₃ j

end Turns.Axis
