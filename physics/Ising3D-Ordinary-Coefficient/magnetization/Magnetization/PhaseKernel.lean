import Magnetization.Approximation
import Magnetization.RowKernel

/-!
# Comparing the angular kernel with the field kernel

For a group at scale `a`, compare its real Fourier majorant directly
with the Poisson kernel at field `1/s`, where `s = √n` in Section 4.
-/

namespace Magnetization

/-- A cosine mode in terms of the circle variable of the Lee–Yang measure. -/
theorem cosine_arg (z : Circle) (j : ℕ) :
    ((z : ℂ) ^ j).re = Real.cos (j * (z : ℂ).arg) := by
  have hz : Complex.exp ((z : ℂ).arg * Complex.I) = (z : ℂ) := by
    simpa only [Circle.norm_coe, Complex.ofReal_one, one_mul]
      using Complex.norm_mul_exp_arg_mul_I (z : ℂ)
  conv_lhs => rw [← hz, ← Complex.exp_natCast_mul]
  rw [show (j : ℂ) * ((z : ℂ).arg * Complex.I) =
    (((j : ℝ) * (z : ℂ).arg : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_ofReal_mul_I_re]

private theorem phase_loss (z : Circle) :
    1 - fold z ≤ (z : ℂ).arg ^ 2 := by
  have h := Real.one_sub_sq_div_two_le_cos (x := (z : ℂ).arg)
  rw [Complex.cos_arg z.coe_ne_zero, Circle.norm_coe, div_one] at h
  unfold fold
  linarith [sq_nonneg (z : ℂ).arg]

/-- The loss from using the same field for all frequency groups is at most
twice the ratio of the larger scale to the smaller scale. -/
theorem kernel_poisson {s a : ℝ} (hs : 1 ≤ s) (ha : 0 < a) (z : Circle) :
    a / (1 + a ^ 2 * (z : ℂ).arg ^ 2) ≤
      2 * max (a / s) (s / a) * poisson (Real.tanh (1 / s)) z 1 := by
  let u := Real.tanh (1 / s)
  let r := max (a / s) (s / a)
  have hs₀ : 0 < s := lt_of_lt_of_le zero_lt_one hs
  have h : 0 < 1 / s := by positivity
  obtain ⟨hlo, hhi⟩ := tanh_bounds h ((div_le_one hs₀).mpr hs)
  have hu : 0 < u := lt_of_lt_of_le (by positivity : 0 < 1 / s / 2) hlo
  have hu₁ : u < 1 := Real.tanh_lt_one _
  have h₂ : 1 / s ≤ 2 * u := by unfold u; linarith
  have hf : fold z ≤ 1 := by
    have hRe := Complex.re_le_norm (z : ℂ)
    rw [Circle.norm_coe] at hRe
    unfold fold
    linarith
  have hd : 1 - fold z * (1 - u ^ 2) ≤ (1 / s) ^ 2 + (z : ℂ).arg ^ 2 := by
    linarith [phase_loss z, mul_le_of_le_one_left (sq_nonneg u) hf, pow_le_pow_left₀ hu.le hhi 2]
  have hr : 0 ≤ r := (div_nonneg ha.le hs₀.le).trans (le_max_left _ _)
  rw [poisson, div_one, ← mul_div_assoc, div_le_div_iff₀ (by positivity)
    (poisson_den_pos hu hu₁ z)]
  let v := (z : ℂ).arg ^ 2
  have hv : 0 ≤ v := sq_nonneg _
  calc
    _ ≤ a * ((1 / s) ^ 2 + v) := mul_le_mul_of_nonneg_left hd ha.le
    _ = (a / s + (s / a) * (a ^ 2 * v)) * (1 / s) := by field_simp
    _ ≤ (r + r * (a ^ 2 * v)) * (2 * u) :=
      mul_le_mul (add_le_add (le_max_left _ _)
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))) h₂ h.le
          (by positivity)
    _ = 2 * r * u * (1 + a ^ 2 * v) := by ring

private theorem fold_angle (z : Circle) :
    0 ≤ fold z ∧ fold z ≤ 1 - (z : ℂ).arg ^ 2 / 16 := by
  have h := Complex.abs_re_le_norm (z : ℂ)
  rw [Circle.norm_coe, abs_le] at h
  have hc := Real.cos_le_one_sub_mul_cos_sq (Complex.abs_arg_le_pi (z : ℂ))
  rw [Complex.cos_arg z.coe_ne_zero, Circle.norm_coe, div_one] at hc
  have hπ : 1 / 8 ≤ 2 / Real.pi ^ 2 := by
    apply (le_div_iff₀ (by positivity)).mpr
    nlinarith [Real.pi_lt_four, Real.pi_pos]
  unfold fold
  constructor
  · linarith
  · linarith [mul_le_mul_of_nonneg_right hπ (sq_nonneg (z : ℂ).arg)]

/-- Two-sided comparison of the Poisson kernel with the rational kernel
in the principal angle, uniformly for every scale `s ≥ 1`. -/
theorem poisson_comparable {s : ℝ} (hs : 1 ≤ s) (z : Circle) :
    s / (1 + s ^ 2 * (z : ℂ).arg ^ 2) ≤ 2 * poisson (Real.tanh (1 / s)) z 1 ∧
    poisson (Real.tanh (1 / s)) z 1 ≤ 20 * s / (1 + s ^ 2 * (z : ℂ).arg ^ 2) := by
  have hs₀ : 0 < s := by linarith
  constructor
  · simpa only [div_self hs₀.ne', max_self, mul_one] using kernel_poisson hs hs₀ z
  let u := Real.tanh (1 / s)
  let d := 1 - fold z * (1 - u ^ 2)
  obtain ⟨hu, hu'⟩ := tanh_bounds (by positivity : 0 < 1 / s) ((div_le_one hs₀).mpr hs)
  have hu₀ : 0 < u := lt_of_lt_of_le (by positivity : 0 < 1 / s / 2) hu
  have hu₁ : u < 1 := Real.tanh_lt_one _
  have hd : 0 < d := poisson_den_pos hu₀ hu₁ z
  have h₁ : 1 ≤ 4 * s^2 * d := by
    have hfd : u^2 ≤ d := by
      have hfold : fold z ≤ 1 := by linarith [(fold_angle z).2, sq_nonneg (z:ℂ).arg]
      unfold d
      linarith [mul_le_of_le_one_left (show 0 ≤ 1 - u^2 by nlinarith) hfold]
    calc
      _ = 4 * s^2 * (1 / s / 2)^2 := by field_simp; norm_num
      _ ≤ 4 * s^2 * d := mul_le_mul_of_nonneg_left
        ((pow_le_pow_left₀ (by positivity) hu 2).trans hfd) (by positivity)
  have h₂ : (z : ℂ).arg ^ 2 ≤ 16 * d := by
    unfold d
    linarith [(fold_angle z).2, mul_nonneg (fold_angle z).1 (sq_nonneg u)]
  rw [poisson, div_one, div_le_div_iff₀ hd (by positivity)]
  refine (mul_le_mul_of_nonneg_right hu' (by positivity)).trans ?_
  rw [one_div, inv_mul_le_iff₀ hs₀]
  linarith only [h₁, mul_le_mul_of_nonneg_left h₂ (sq_nonneg s)]

/-- Gaussian decay of the normalized moment kernel on the entire circle. -/
theorem row_gaussian {n : ℕ} (hn : 0 < n) (z : Circle) :
    fold z ^ n / rowMass n ≤
      2 * Real.sqrt n * Real.exp (-(n : ℝ) * (z : ℂ).arg ^ 2 / 16) := by
  have he : fold z ≤ Real.exp (-(z : ℂ).arg ^ 2 / 16) := by
    linarith [(fold_angle z).2, Real.add_one_le_exp (-(z : ℂ).arg ^ 2 / 16)]
  have hp := pow_le_pow_left₀ (fold_angle z).1 he n
  rw [← Real.exp_natCast_mul, show (n:ℝ) * (-(z:ℂ).arg ^ 2 / 16) =
    -(n:ℝ) * (z:ℂ).arg ^ 2 / 16 by ring] at hp
  have hm := (div_le_iff₀ (by positivity : 0 < Real.sqrt n)).mp (rowMass_lower hn)
  rw [div_le_iff₀ (rowMass_pos n)]
  refine hp.trans ?_
  rw [mul_right_comm, mul_comm 2, mul_assoc]
  nlinarith only [mul_le_mul_of_nonneg_right hm
    (Real.exp_pos (-(n : ℝ) * (z : ℂ).arg ^ 2 / 16)).le]

/-- The same field kernel controls the full angular Gaussian majorant. -/
theorem gaussian_poisson {n : ℕ} (hn : 0 < n) (z : Circle) :
    2 * Real.sqrt n * Real.exp (-(n : ℝ) * (z : ℂ).arg ^ 2 / 16) ≤
      64 * poisson (Real.tanh (1 / Real.sqrt n)) z 1 := by
  have hs : 1 ≤ Real.sqrt n := Real.one_le_sqrt.mpr (by exact_mod_cast hn)
  have hp := (poisson_comparable hs z).1
  rw [Real.sq_sqrt (by positivity)] at hp
  have he : 1 + (n : ℝ) * (z : ℂ).arg ^ 2 ≤
      16 * Real.exp ((n : ℝ) * (z : ℂ).arg ^ 2 / 16) := by
    linarith [Real.add_one_le_exp ((n : ℝ) * (z : ℂ).arg ^ 2 / 16)]
  calc
    _ ≤ 32 * (Real.sqrt n / (1 + (n : ℝ) * (z : ℂ).arg ^ 2)) := by
      rw [neg_mul, neg_div, Real.exp_neg, ← div_eq_mul_inv, ← mul_div_assoc,
        div_le_div_iff₀ (by positivity) (by positivity)]
      linarith only [mul_le_mul_of_nonneg_left he (Real.sqrt_nonneg (n:ℝ))]
    _ ≤ _ := by linarith only [hp]

end Magnetization
