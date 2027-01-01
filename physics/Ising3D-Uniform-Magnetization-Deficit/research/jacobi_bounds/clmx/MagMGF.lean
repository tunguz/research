import PerBase

/-!
# Magnetization generating function on a periodic cube

The normalized zero-field weights give a finite sum of entire functions.
Spin reversal identifies the two real endpoints in the disk estimate.
-/

noncomputable section
namespace Ising3D.Per
open ConstructiveQFT.Model.Ising3D.ScalingLimit DSS

/-- Moment generating function of the total spin scaled by `H`. -/
def magF (n : ℕ) (H : ℝ) (z : ℂ) : ℂ := if hn : n = 0 then 1 else
  letI : NeZero n := ⟨hn⟩
  (∑ σ : T n → Bool, (mass (J n) 0 σ : ℂ) *
    Complex.exp (z * ((H * ∑ x, sgn (σ x) : ℝ) : ℂ))) / (Z n 0 : ℂ)

theorem magF_diff (n : ℕ) (H : ℝ) : Differentiable ℂ (magF n H) := by
  unfold magF
  by_cases hn : n = 0
  · simp only [dite_eq_left hn]
    exact differentiable_const _
  simp only [dite_eq_right hn]
  apply Differentiable.div_const
  apply Differentiable.fun_sum
  intro σ _
  exact (differentiable_const _).mul (differentiable_id.mul_const _).cexp

private theorem Z_field_sum (n : ℕ) [NeZero n] (H t : ℝ) :
    Z n (t * H) = ∑ σ : T n → Bool, mass (J n) 0 σ *
      Real.exp (t * (H * ∑ x, sgn (σ x))) := by
  unfold Z part
  refine Finset.sum_congr ?_ fun σ _ => ?_
  · exact congrArg (@Finset.univ (T n → Bool)) (Subsingleton.elim _ _)
  simpa only [zero_add, ← Finset.mul_sum, mul_assoc] using
    mass_field_add (J n) 0 (fun _ => t * H) σ

private theorem exp_pressure (n : ℕ) [NeZero n] (h : ℝ) :
    Real.exp ((n : ℝ)^3 * (pressure h n - pressure 0 n)) = Z n h / Z n 0 := by
  have hn : (n : ℝ)^3 ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne n))
  simp only [pressure, dite_eq_right (NeZero.ne n), pres, ← sub_div, mul_div_cancel₀ _ hn]
  rw [lp, lp, Real.exp_sub, Real.exp_log (show 0 < Z n h from part_pos _ _),
    Real.exp_log (show 0 < Z n 0 from part_pos _ _)]

theorem magF_real (n : ℕ) (H t : ℝ) :
    magF n H (t : ℂ) =
      (Real.exp ((n : ℝ)^3 * (pressure (t * H) n - pressure 0 n)) : ℂ) := by
  by_cases hn : n = 0
  · simp [hn, magF]
  let : NeZero n := ⟨hn⟩
  rw [magF, dite_eq_right hn, exp_pressure, Z_field_sum n H t]
  simp only [Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_exp]

private theorem Z_neg_field (n : ℕ) [NeZero n] (h : ℝ) : Z n (-h) = Z n h :=
  part_neg (J n) (fun _ => h)

theorem magF_even (n : ℕ) (H t : ℝ) :
    magF n H ((-t : ℝ) : ℂ) = magF n H (t : ℂ) := by
  by_cases hn : n = 0
  · simp [hn, magF]
  let : NeZero n := ⟨hn⟩
  rw [magF_real, magF_real, exp_pressure, exp_pressure, neg_mul, Z_neg_field]

private theorem exp_endpoints {s R : ℝ} (hs : |s| ≤ R) (x : ℝ) :
    Real.exp (s * x) ≤ Real.exp (R * x) + Real.exp (-R * x) := by
  rcases le_total 0 x with hx | hx
  · exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (abs_le.mp hs).2 hx)).trans
      (le_add_of_nonneg_right (Real.exp_pos _).le)
  · exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right (abs_le.mp hs).1 hx)).trans
      (le_add_of_nonneg_left (Real.exp_pos _).le)

theorem magF_bound (n : ℕ) (H R : ℝ) (z : ℂ) (hz : ‖z‖ ≤ R) :
    ‖magF n H z‖ ≤ 2 * Real.exp ((n : ℝ)^3 * (pressure (R * H) n - pressure 0 n)) := by
  by_cases hn : n = 0
  · norm_num [hn, magF]
  let : NeZero n := ⟨hn⟩
  have h0 : 0 < Z n 0 := part_pos _ _
  rw [magF, dite_eq_right hn, norm_div, Complex.norm_real, Real.norm_of_nonneg h0.le,
    exp_pressure, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ h0.le
  have he : 2 * Z n (R * H) = Z n (R * H) + Z n (-R * H) := by
    rw [neg_mul, Z_neg_field, two_mul]
  rw [he, Z_field_sum n H R, Z_field_sum n H (-R), ← Finset.sum_add_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun σ _ => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (mass_pos _ _ _).le,
    Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero, ← mul_add]
  exact mul_le_mul_of_nonneg_left (exp_endpoints ((Complex.abs_re_le_norm z).trans hz) _)
    (mass_pos _ _ _).le

end Ising3D.Per
