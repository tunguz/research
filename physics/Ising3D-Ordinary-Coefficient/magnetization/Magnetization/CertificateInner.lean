import Magnetization.CertificateTail

/-!
# Inner disk and semicircle constants in Section 5

All constants are exact real numbers. The small-cluster bound uses the five
tree counts and the five half-boundary lower bounds in the paper. The large
clusters use the ratio of successive *even* boundary sizes.
-/

noncomputable section

namespace Magnetization.Certificate.Inner

open Real

def R : ℝ := 0.17
def F : ℝ := 0.235
def q : ℝ := 0.563
def δ : ℝ := 0.026
def P : ℝ := 1 - q ^ 3
def D : ℝ := 1 + q + q ^ 2
def τ : ℝ := √R / (1 - δ)
def z₀ : ℝ := (1 - δ) * P

lemma tau_sq : τ ^ 2 = R / (1 - δ) ^ 2 := by
  rw [τ, div_pow, sq_sqrt (by norm_num [R])]

lemma geometric_decay : τ ^ 4 * D < q ^ 4 := by
  rw [show τ ^ 4 = (τ ^ 2) ^ 2 by ring, tau_sq]
  norm_num [R, δ, D, q]

/-- Bound from clusters of sizes one to five. -/
def small : ℝ :=
  τ ^ 6 + (6 * P) * τ ^ 10 + (6 * P) ^ 2 * 2 * τ ^ 14 +
    (6 * P) ^ 3 * 5 * τ ^ 16 + (6 * P) ^ 4 * 14 * τ ^ 20

/-- Maximum loss in converting to percolation weights for boundary size at least 22. -/
def large : ℝ := D ^ 4 * (τ / q) ^ 22

theorem deletion_slack : z₀ * (small + large) < 0.0252 ∧ (0.0252 : ℝ) < δ := by
  have hp (n : ℕ) : τ ^ (2 * n) = (R / (1 - δ) ^ 2) ^ n := by
    rw [pow_mul, tau_sq]
  unfold small large
  rw [div_pow, show τ ^ 6 = _ from hp 3, show τ ^ 10 = _ from hp 5,
    show τ ^ 14 = _ from hp 7, show τ ^ 16 = _ from hp 8,
    show τ ^ 20 = _ from hp 10, show τ ^ 22 = _ from hp 11]
  norm_num [z₀, P, D, R, δ, q]

theorem inner_height : exp (-F) < z₀ := by
  have hz : 0 < z₀ := by norm_num [z₀, P, δ, q]
  have h : 1 < z₀ * ∑ i ∈ Finset.range 5, F ^ i / (Nat.factorial i : ℝ) := by
    norm_num [Finset.sum_range_succ, Nat.factorial, F, z₀, P, δ, q]
  rw [exp_neg, inv_eq_one_div, div_lt_iff₀ (exp_pos _)]
  exact h.trans_le (mul_le_mul_of_nonneg_left
    (sum_le_exp_of_nonneg (by norm_num [F]) 5) hz.le)

lemma sqrt_R_bounds : 0.4123 < √R ∧ √R < 0.4124 := by
  constructor
  · exact (lt_sqrt (by norm_num)).2 (by norm_num [R])
  · exact (sqrt_lt (by norm_num [R]) (by norm_num)).2 (by norm_num [R])

theorem arc_correction : 0.11 < 4 * F * √R * (1 - R / 3) / π := by
  rw [lt_div_iff₀ pi_pos]
  unfold F R
  linarith only [pi_lt_d4, show 0.4123 < √(0.17 : ℝ) from sqrt_R_bounds.1]

theorem arc_upper : 4 * F * √R / π < 0.1235 := by
  rw [div_lt_iff₀ pi_pos]
  unfold F
  linarith only [pi_gt_d4, sqrt_R_bounds.2]

theorem series_tail_coefficient :
    (3 * 4.2 + 5 * 0.275) / 8 < (9 : ℝ) / 5 := by norm_num

theorem inner_series_tail :
    9 / 5 * R ^ 2 / (1 - R) < 4.2 - 0.275 - 0.11 - 3.75 := by norm_num [R]

theorem cubic_cancellation : (0.8375 : ℝ) = 4.2 / 6 + 0.275 / 2 := by norm_num

/-- A global lower bound obtained by comparing derivatives at nonnegative x. -/
lemma arctan_cubic {x : ℝ} (hx : 0 ≤ x) : x * (1 - x ^ 2 / 3) ≤ arctan x := by
  have hm : Monotone (fun t : ℝ ↦ arctan t - (t - t ^ 3 / 3)) := by
    apply monotone_of_hasDerivAt_nonneg (f' := fun t ↦ 1 / (1 + t ^ 2) - (1 - 3 * t ^ 2 / 3))
    · intro t
      simpa using! (hasDerivAt_arctan t).sub
        ((hasDerivAt_id' t).sub (((hasDerivAt_id' t).pow 3).div_const 3))
    · intro t
      change 0 ≤ 1 / (1 + t ^ 2) - (1 - 3 * t ^ 2 / 3)
      rw [sub_nonneg, le_div_iff₀ (by positivity)]
      linarith [sq_nonneg (t ^ 2)]
  have h := hm hx
  simp at h
  linarith

lemma arctan_scale {x y : ℝ} (hx : 0 ≤ x) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    y * arctan x ≤ arctan (y * x) := by
  have hm : Monotone (fun t : ℝ ↦ arctan (y * t) - y * arctan t) := by
    apply monotone_of_hasDerivAt_nonneg
      (f' := fun t ↦ 1 / (1 + (y * t) ^ 2) * y - y * (1 / (1 + t ^ 2)))
    · intro t
      simpa using! ((hasDerivAt_id' t).const_mul y).arctan.sub
        ((hasDerivAt_arctan t).const_mul y)
    · intro t
      change 0 ≤ 1 / (1 + (y * t) ^ 2) * y - y * (1 / (1 + t ^ 2))
      rw [sub_nonneg, mul_comm _ y, mul_pow]
      have hyy : y ^ 2 ≤ 1 := pow_le_one₀ hy.1 hy.2
      exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity)
        (by nlinarith [sq_nonneg t])) hy.1
  simpa using hm hx

/-- The harmonic correction dominates the linear term on the upper unit semicircle. -/
theorem arc_lower_at_boundary {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    0.11 * y ≤ 2 * F / π * arctan (2 * √R * y / (1 - R)) := by
  have hR : 0 ≤ R := by norm_num [R]
  have hF : 0 ≤ F := by norm_num [F]
  have he : 2 * arctan (√R) = arctan (2 * √R / (1 - R)) := by
    rw [two_mul, arctan_add (by rw [← sq, sq_sqrt hR]; norm_num [R]), ← two_mul, ← sq, sq_sqrt hR]
  have ha := arctan_cubic (sqrt_nonneg R)
  rw [sq_sqrt hR] at ha
  calc
    _ ≤ 4 * F * √R * (1 - R / 3) / π * y :=
      mul_le_mul_of_nonneg_right arc_correction.le hy.1
    _ = 2 * F / π * (y * (2 * (√R * (1 - R / 3)))) := by ring
    _ ≤ 2 * F / π * (y * (2 * arctan (√R))) := by
      have := hy.1
      gcongr
    _ = 2 * F / π * (y * arctan (2 * √R / (1 - R))) := by rw [he]
    _ ≤ 2 * F / π * arctan (y * (2 * √R / (1 - R))) :=
      mul_le_mul_of_nonneg_left (arctan_scale
        (div_nonneg (by positivity) (by norm_num [R])) hy) (by positivity)
    _ = _ := by ring_nf

/-- The two estimates for the argument term on the horizontal lines. -/
theorem arc_upper_inside {a r : ℝ} (ha : 0 ≤ a) (hr : R < r) :
    2 * F / π * arctan (2 * √R * a / (r - R)) ≤ min F (0.1235 * a / (r - R)) := by
  have hF : 0 ≤ F := by norm_num [F]
  have hd : 0 < r - R := sub_pos.mpr hr
  apply le_min
  · calc
      _ ≤ 2 * F / π * (π / 2) :=
        mul_le_mul_of_nonneg_left (arctan_lt_pi_div_two _).le (by positivity)
      _ = F := by field_simp
  · calc
      _ ≤ 2 * F / π * (2 * √R * a / (r - R)) :=
        mul_le_mul_of_nonneg_left (arctan_le_self (by positivity)) (by positivity)
      _ = 4 * F * √R / π * a / (r - R) := by ring
      _ ≤ _ := by gcongr; exact arc_upper.le

/-- The first and third corrections leave enough room for the entire tail
of the imaginary part of the series throughout the upper half-disk. -/
theorem inner_correction {w : ℂ} (hw : ‖w‖ ^ 2 ≤ R) (hy : 0 ≤ w.im) :
    0 ≤ (4.2 - 0.275) * w.im + (4.2 / 6 + 0.275 / 2) * (w ^ 3).im +
      (∑' j : ℕ, tailTerm w j) - 0.11 * w.im - 3.75 * w.im - 0.8375 * (w ^ 3).im := by
  obtain ⟨hs, hb⟩ := tail_bound hw (by norm_num [R])
  have ht := norm_tsum_le_tsum_norm (f := tailTerm w) (by simpa [Real.norm_eq_abs] using hs)
  simp only [Real.norm_eq_abs] at ht
  rw [abs_of_nonneg hy] at hb
  have hl := (abs_le.mp (ht.trans hb)).1
  linarith only [hl, mul_le_mul_of_nonneg_right inner_series_tail.le hy]

end Magnetization.Certificate.Inner
