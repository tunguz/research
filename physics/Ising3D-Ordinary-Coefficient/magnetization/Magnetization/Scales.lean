import Ising.Shared.Foundations.Prelude

/-!
# Uniform summation of the inversion errors

The scales in §4 of the ordinary-coefficient paper have ratio 1.001.
Instead of splitting them at the unknown crossing of √n, telescope the
decrease of 1/(1+t), where t is the scale divided by √n.
-/

noncomputable section

namespace Magnetization

open MeasureTheory

/-- The angular integral for the Taylor remainder in §4.4, uniform even
when the radius tends to zero. The change of variables is x = √(nr) θ. -/
theorem angular_gaussian_bound {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n r : ℝ), 0 < n → 0 < r →
      Real.sqrt (n * r) * (∫ θ in -Real.pi..Real.pi,
        r * θ ^ 2 * Real.exp (-c * n * r * θ ^ 2)) ≤ C / n := by
  let f (x : ℝ) := x ^ 2 * Real.exp (-c * x ^ 2)
  have hf : Integrable f := by
    simpa only [f, Real.rpow_two] using
      integrable_rpow_mul_exp_neg_mul_sq hc (by norm_num : (-1 : ℝ) < 2)
  have hpos (x : ℝ) : 0 ≤ f x := by unfold f; positivity
  refine ⟨(∫ x, f x) + 1, add_pos_of_nonneg_of_pos (integral_nonneg hpos) zero_lt_one, ?_⟩
  intro n r hn hr
  let s := Real.sqrt (n * r)
  have hs : 0 < s := Real.sqrt_pos.2 (by positivity)
  have hs2 : s ^ 2 = n * r := Real.sq_sqrt (by positivity)
  apply (le_div_iff₀ hn).2
  calc
    _ = s * ∫ θ in -Real.pi..Real.pi, n * (r * θ ^ 2 * Real.exp (-c * n * r * θ ^ 2)) := by
      rw [intervalIntegral.integral_const_mul]
      unfold s
      ring
    _ = s • ∫ θ in -Real.pi..Real.pi, f (s * θ) := by
      rw [smul_eq_mul]
      congr 1
      apply intervalIntegral.integral_congr
      intro θ _
      dsimp [f]
      rw [mul_pow, hs2]
      ring_nf
    _ = ∫ x in s * -Real.pi..s * Real.pi, f x :=
      intervalIntegral.smul_integral_comp_mul_left f s
    _ ≤ ∫ x, f x := by
      rw [intervalIntegral.integral_of_le
        (mul_le_mul_of_nonneg_left (neg_le_self Real.pi_pos.le) hs.le)]
      exact setIntegral_le_integral hf (ae_of_all _ hpos)
    _ ≤ _ := by linarith

/-- The envelope in the proof of the main theorem after using `I(x) ≥ x²`. -/
def weight (t : ℝ) : ℝ := max t (t ^ 3) * Real.exp (-0.004 * t ^ 2)

lemma weight_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ weight t :=
  mul_nonneg (ht.trans (le_max_left _ _)) (Real.exp_pos _).le

/-- Convert the right-hand side of the inversion lemma, with the common
factor removed, to the uniform envelope. Here `I` stands for `I(a/n)`. -/
theorem inversion_weight_le {n a I : ℝ} (hn : 0 < n) (ha : 0 < a)
    (hI : (a / n) ^ 2 ≤ I) :
    a ^ 2 / n * max (a / Real.sqrt n) (Real.sqrt n / a) * Real.exp (-0.004 * n * I) ≤
      weight (a / Real.sqrt n) := by
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 hn
  have hscale : a ^ 2 / n = (a / Real.sqrt n) ^ 2 := by
    rw [div_pow, Real.sq_sqrt hn.le]
  have hrate : (a / Real.sqrt n) ^ 2 ≤ n * I := by
    rw [← hscale]
    calc
      _ = n * (a / n) ^ 2 := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hI hn.le
  have hlinear : (a / Real.sqrt n) ^ 2 * (Real.sqrt n / a) = a / Real.sqrt n := by
    field_simp
  rw [weight, hscale, mul_max_of_nonneg _ _ (sq_nonneg _), hlinear, ← pow_succ, max_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Real.exp_le_exp.mpr (by linarith)

private lemma weight_step {t : ℝ} (ht : 0 ≤ t) :
    weight t ≤ 1000000000 * (1 / (1 + t) - 1 / (1 + 1.001 * t)) := by
  have hmax : max t (t ^ 3) ≤ t * (1 + t ^ 2) := by
    apply max_le <;> nlinarith [show 0 ≤ t ^ 3 by positivity]
  have hprod : (1 + t) * (1 + 1.001 * t) ≤ 4 * (1 + t ^ 2) := by
    nlinarith [sq_nonneg (t - 1)]
  have hgauss : 1 + t ^ 2 ≤ 500 * Real.exp (0.002 * t ^ 2) := by
    linarith [Real.add_one_le_exp (0.002 * t ^ 2)]
  have hbound : max t (t ^ 3) * ((1 + t) * (1 + 1.001 * t)) ≤
      1000000 * t * Real.exp (0.004 * t ^ 2) := by
    calc
      _ ≤ t * (1 + t ^ 2) * (4 * (1 + t ^ 2)) :=
        mul_le_mul hmax hprod (by positivity) (by positivity)
      _ = 4 * t * (1 + t ^ 2) ^ 2 := by ring
      _ ≤ 4 * t * (500 * Real.exp (0.002 * t ^ 2)) ^ 2 := by gcongr
      _ = _ := by
        rw [show (0.004 : ℝ) * t ^ 2 = 0.002 * t ^ 2 + 0.002 * t ^ 2 by ring,
          Real.exp_add]
        ring
  rw [weight, neg_mul, Real.exp_neg, ← div_eq_mul_inv]
  calc
    _ ≤ 1000000 * t / ((1 + t) * (1 + 1.001 * t)) :=
      (div_le_div_iff₀ (Real.exp_pos _) (by positivity)).2 hbound
    _ = _ := by field_simp; ring

/-- Uniform in the number of scales and the location of the crossing. -/
theorem scale_sum_bound : ∃ C : ℝ, 0 < C ∧ ∀ (s : ℝ), 1 ≤ s → ∀ (N : ℕ),
    (∑ i ∈ Finset.range N, weight (((1.001 : ℝ) ^ i) / s)) ≤ C := by
  refine ⟨1000000000, by norm_num, ?_⟩
  intro s hs N
  have hspos : 0 < s := by linarith
  let f (i : ℕ) := 1 / (1 + (1.001 : ℝ) ^ i / s)
  have hf (i : ℕ) : 0 ≤ f i := by unfold f; positivity
  have h0 : f 0 ≤ 1 := by
    unfold f
    apply (div_le_iff₀ (by positivity)).2
    simpa using (show 0 ≤ (1 : ℝ) / s by positivity)
  calc
    _ ≤ ∑ i ∈ Finset.range N, 1000000000 * (f i - f (i + 1)) := by
      refine Finset.sum_le_sum fun i _ => ?_
      unfold f
      rw [pow_succ', mul_div_assoc]
      exact weight_step (by positivity)
    _ = 1000000000 * (f 0 - f N) := by
      rw [← Finset.mul_sum, Finset.sum_range_sub']
    _ ≤ _ := by linarith [hf N]

end Magnetization
