import Ising.Shared.Foundations.Prelude

/-!
# Strict bounds at the upper semicircle's endpoint

Section 5 compares the two heights at `s = 1`. Express each inverse
hyperbolic sine by its exponential and enclose the exponential with
finite Taylor sums. The bounds below use rational arithmetic.
-/

namespace Magnetization.Certificate.Outer

open Real

private lemma arsinh_five_lt : arsinh 5 < 2.313 := by
  rw [← exp_lt_exp, exp_arsinh]
  refine lt_trans (b := (5 + 5.1 : ℝ)) ?_ ?_
  · apply add_lt_add_right
    exact (sqrt_lt' (by norm_num)).2 (by norm_num)
  · apply lt_of_lt_of_le _ (sum_le_exp_of_nonneg (by norm_num) 10)
    norm_num [Finset.sum_range_succ, Nat.factorial]

private lemma arsinh_fifth_lt : arsinh (1 / 5) < 0.199 := by
  rw [← exp_lt_exp, exp_arsinh]
  refine lt_trans (b := (1 / 5 + 1.02 : ℝ)) ?_ ?_
  · apply add_lt_add_right
    exact (sqrt_lt' (by norm_num)).2 (by norm_num)
  · apply lt_of_lt_of_le _ (sum_le_exp_of_nonneg (by norm_num) 4)
    norm_num [Finset.sum_range_succ, Nat.factorial]

private lemma lt_arsinh_one : 0.881 < arsinh 1 := by
  rw [← exp_lt_exp, exp_arsinh]
  refine lt_trans (b := (1 + 1.414 : ℝ)) ?_ ?_
  · apply lt_of_le_of_lt (exp_bound' (by norm_num) (by norm_num) (n := 5) (by norm_num))
    norm_num [Finset.sum_range_succ, Nat.factorial]
  · apply add_lt_add_right
    exact lt_sqrt_of_sq_lt (by norm_num)

/-- The outer-circle comparison at `s = 1`, with the strict separator 3.31. -/
theorem height_bounds :
    arsinh 5 + 5 * arsinh (1 / 5) < 3.31 ∧
    (3.31 : ℝ) < 4.2 * arsinh 1 - 0.275 * sqrt 2 := by
  have hs : sqrt 2 < 1.415 := (sqrt_lt' (by norm_num)).2 (by norm_num)
  constructor
  · linarith [arsinh_five_lt, arsinh_fifth_lt]
  · linarith [lt_arsinh_one]

end Magnetization.Certificate.Outer
