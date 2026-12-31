import Magnetization.PairRatios

/-!
# Variance of the number of empty pairs in a prefix

The estimates in Proposition 2.2 concern sampling *without replacement*.
Mark enumerators give the first two factorial moments after conditioning
on the total number of marks.
-/

open Polynomial Finset
noncomputable section
namespace Magnetization.Pairs

/-- Enumerate words by marks, weighting by a function of the number of
empty pairs in the first `m` positions. -/
private def weighted (N m : ℕ) (f : ℝ → ℝ) : ℝ[X] :=
  ∑ w : Word N, C (f (empties m w)) * X ^ marks w

private theorem weighted_step (N m : ℕ) (f : ℝ → ℝ) :
    weighted (N+1) (m+1) f = (1+X)^2 * weighted N m f +
      weighted N m (fun x ↦ f (1+x) - f x) := by
  unfold weighted
  rw [sum_words, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  simp [marks_cons, empties, pow_add]
  ring

/-- A distinguished empty pair uses two slots and may lie anywhere
in the prefix. Multiplication by `(1+X)^2` also covers `N = 0`. -/
private theorem first_weighted (N m : ℕ) (hm : m ≤ N) :
    (1+X)^2 * weighted N m id = C (m : ℝ) * (1+X)^(2*N) := by
  induction N generalizing m with
  | zero =>
    obtain rfl : m = 0 := by omega
    simp [weighted, empties]
  | succ N ih =>
    cases m with
    | zero => simp [weighted, empties]
    | succ m =>
      have h : weighted N m (fun x ↦ id (1+x) - id x) = (1+X)^(2*N) := by
        simpa [weighted] using all_words N
      rw [weighted_step, h, ih m (by omega), Nat.mul_succ, pow_add, Nat.cast_succ, map_add, map_one]
      ring

/-- Two distinct distinguished empty pairs use four slots. -/
private theorem second_weighted (N m : ℕ) (hm : m ≤ N) :
    (1+X)^4 * weighted N m (fun x ↦ x * (x-1)) =
      C ((m : ℝ) * (m-1)) * (1+X)^(2*N) := by
  induction N generalizing m with
  | zero =>
    obtain rfl : m = 0 := by omega
    simp [weighted, empties]
  | succ N ih =>
    cases m with
    | zero => simp [weighted, empties]
    | succ m =>
      have h : weighted N m (fun x ↦ (1+x) * (1+x-1) - x * (x-1)) =
          2 * weighted N m id := by
        unfold weighted
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        simp only [map_sub, map_mul, map_add, map_one, id_eq]
        ring
      rw [weighted_step, h, Nat.mul_succ, pow_add, Nat.cast_succ]
      calc
        _ = (1+X)^2 * ((1+X)^4 * weighted N m (fun x ↦ x * (x-1))) +
            2 * (1+X)^2 * ((1+X)^2 * weighted N m id) := by ring
        _ = _ := by
          rw [ih m (by omega), first_weighted N m (by omega)]
          simp only [map_sub, map_mul, map_add, map_one]
          ring

private theorem weighted_coeff (n j m : ℕ) (f : ℝ → ℝ) :
    (weighted (3*n) m f).coeff j = ∑ w ∈ markings n j, f (empties m w) := by
  simp only [weighted, finsetSum_coeff, coeff_C_mul, coeff_X_pow, markings, sum_filter,
    eq_comm (a := j), mul_ite, mul_one, mul_zero]

/-- The first moment over the fixed-rank sample. -/
theorem sum_empties (n j m : ℕ) (hn : 0 < n) (hm : m ≤ 3*n) :
    (∑ w ∈ markings n j, (empties m w : ℝ)) = (m : ℝ) * (Nat.choose (6*n-2) j : ℝ) := by
  have h : weighted (3*n) m id = C (m : ℝ) * (1+X)^(6*n-2) := by
    have hp : (1+X : ℝ[X]) ≠ 0 := by
      intro h
      simpa using congrArg (fun p : ℝ[X] ↦ p.eval 0) h
    apply mul_left_cancel₀ (pow_ne_zero 2 hp)
    rw [first_weighted _ _ hm, mul_left_comm _ (C _), ← pow_add, show 2+(6*n-2) = 2*(3*n) by omega]
  have hcoeff := weighted_coeff n j m id
  simp only [id_eq] at hcoeff
  rw [← hcoeff, h, coeff_C_mul, coeff_one_add_X_pow]

/-- The second factorial moment over the fixed-rank sample. -/
theorem sum_empties_factorial (n j m : ℕ) (hn : 0 < n) (hm : m ≤ 3*n) :
    (∑ w ∈ markings n j, (empties m w : ℝ) * ((empties m w : ℝ)-1)) =
      (m : ℝ) * (m-1) * (Nat.choose (6*n-4) j : ℝ) := by
  have h : weighted (3*n) m (fun x ↦ x * (x-1)) =
      C ((m : ℝ) * (m-1)) * (1+X)^(6*n-4) := by
    have hp : (1+X : ℝ[X]) ≠ 0 := by
      intro h
      simpa using congrArg (fun p : ℝ[X] ↦ p.eval 0) h
    apply mul_left_cancel₀ (pow_ne_zero 4 hp)
    rw [second_weighted _ _ hm, mul_left_comm _ (C _), ← pow_add, show 4+(6*n-4) = 2*(3*n) by omega]
  rw [← weighted_coeff n j m (fun x ↦ x * (x-1)), h, coeff_C_mul, coeff_one_add_X_pow]

/-- Negative correlation between distinct empty pairs leaves at most the
sum of the individual variances. -/
theorem variance_quarter (n j m : ℕ) (hn : 0 < n) (hj : j ≤ 6*n) (hm : m ≤ 3*n) :
    (∑ w ∈ markings n j, ((empties m w : ℝ) - m * emptyMean n j)^2) ≤
      ((markings n j).card : ℝ) * m / 4 := by
  let z := emptyMean n j
  let d := ((markings n j).card : ℝ)
  have h1 : (∑ w ∈ markings n j, (empties m w : ℝ)) = m * z * d := by
    have hd : (Nat.choose (6*n) j : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hj).ne'
    unfold d z emptyMean
    rw [markings_card, sum_empties n j m hn hm]
    field_simp
  have h2 : (∑ w ∈ markings n j, (empties m w : ℝ) * ((empties m w : ℝ)-1)) ≤
      m * ((m : ℝ)-1) * (z^2 * d) := by
    have hm0 : 0 ≤ (m : ℝ) * (m-1) := by
      cases m with
      | zero => simp
      | succ k => simp; positivity
    rw [sum_empties_factorial n j m hn hm]
    unfold d
    rw [markings_card]
    exact mul_le_mul_of_nonneg_left (emptyMean_second_mul n j hn hj) hm0
  change _ ≤ d * m / 4
  calc
    _ = (∑ w ∈ markings n j, (empties m w : ℝ) * ((empties m w : ℝ)-1)) +
        (1 - 2*m*z) * (∑ w ∈ markings n j, (empties m w : ℝ)) + d * (m*z)^2 := by
      have hc : d * (m*z)^2 = ∑ _w ∈ markings n j, (m*z)^2 := by
        simp [d]
      rw [hc, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      dsimp only [z]
      ring
    _ ≤ m * ((m : ℝ)-1) * (z^2 * d) + (1 - 2*m*z) * (m*z*d) + d * (m*z)^2 := by
      rw [h1]
      exact add_le_add_left (add_le_add_left h2 _) _
    _ = d * m * (z - z^2) := by ring
    _ ≤ d * m / 4 := by
      rw [div_eq_mul_one_div]
      apply mul_le_mul_of_nonneg_left _ (by unfold d; positivity)
      nlinarith [sq_nonneg (z - 1/2)]

end Magnetization.Pairs
