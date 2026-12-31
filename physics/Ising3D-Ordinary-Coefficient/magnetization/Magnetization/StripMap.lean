import Ising.Shared.Foundations.Prelude

/-!
# The temperature coordinate on a horizontal strip

For `|im X| < π/2` the exponential sends the strip to the right half-plane.
The Cayley transform followed by squaring then covers the open unit disk.
The growth ratio is constant along each horizontal line.
-/

namespace Magnetization

/-- Complex temperature in §4.3, expressed by exponentials. -/
noncomputable def stripY (X : ℂ) : ℂ :=
  ((Complex.exp X - 1) / (Complex.exp X + 1)) ^ 2

private theorem strip_exp_re_pos {X : ℂ} (hX : |X.im| < Real.pi / 2) :
    0 < (Complex.exp X).re := by
  rw [Complex.exp_re]
  exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo (abs_lt.mp hX))

private theorem strip_denom_ne {X : ℂ} (hX : |X.im| < Real.pi / 2) :
    Complex.exp X + 1 ≠ 0 := by
  intro h
  have h' := congrArg Complex.re h
  rw [Complex.add_re, Complex.one_re, Complex.zero_re] at h'
  linarith [strip_exp_re_pos hX]

theorem stripY_diff {X : ℂ} (hX : |X.im| < Real.pi / 2) :
    DifferentiableAt ℂ stripY X := by
  have hd : DifferentiableAt ℂ Complex.exp X := Complex.differentiableAt_exp
  exact ((hd.sub_const 1).div (hd.add_const 1) (strip_denom_ne hX)).pow 2

private theorem stripY_gap {X : ℂ} (hX : |X.im| < Real.pi / 2) :
    1 - ‖stripY X‖ =
      4 * Real.exp X.re * Real.cos X.im / ‖Complex.exp X + 1‖ ^ 2 := by
  have hden := pow_ne_zero 2 (norm_ne_zero_iff.mpr (strip_denom_ne hX))
  rw [stripY, norm_pow, norm_div, div_pow, eq_div_iff hden, sub_mul, one_mul,
    div_mul_cancel₀ _ hden, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_add, Complex.normSq_sub, map_one (starRingEnd ℂ), mul_one, Complex.exp_re]
  ring

theorem stripY_norm_lt {X : ℂ} (hX : |X.im| < Real.pi / 2) : ‖stripY X‖ < 1 := by
  rw [← sub_pos, stripY_gap hX]
  have hc := Real.cos_pos_of_mem_Ioo (abs_lt.mp hX)
  have hd := norm_pos_iff.mpr (strip_denom_ne hX)
  positivity

/-- The ratio `D(Y)` equals the secant of the height. -/
theorem stripY_ratio {X : ℂ} (hX : |X.im| < Real.pi / 2) :
    ‖1 - stripY X‖ / (1 - ‖stripY X‖) = 1 / Real.cos X.im := by
  have hn : 1 - stripY X = 4 * Complex.exp X / (Complex.exp X + 1) ^ 2 := by
    have hd := strip_denom_ne hX
    unfold stripY
    field_simp
    ring
  rw [hn, stripY_gap hX, norm_div, norm_mul, norm_pow, Complex.norm_exp]
  have hd := norm_pos_iff.mpr (strip_denom_ne hX)
  have hc := Real.cos_pos_of_mem_Ioo (abs_lt.mp hX)
  have he := Real.exp_pos X.re
  norm_num
  field_simp

theorem stripY_eq_tanh_sq (X : ℂ) : stripY X = Complex.tanh (X / 2) ^ 2 := by
  rw [stripY, Complex.tanh, Complex.sinh, Complex.cosh,
    div_div_div_cancel_right₀ (two_ne_zero : (2 : ℂ) ≠ 0)]
  symm
  rw [← mul_div_mul_left _ _ (Complex.exp_ne_zero (X / 2)), mul_sub, mul_add,
    ← Complex.exp_add, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, add_halves]

/-- The real axis is mapped into the physical temperature interval. -/
theorem stripY_real {X : ℂ} (hX : X.im = 0) :
    ∃ y : ℝ, y ∈ Set.Ico (0 : ℝ) 1 ∧ stripY X = y := by
  obtain ⟨x, rfl⟩ : ∃ x : ℝ, (x : ℂ) = X := ⟨X.re, Complex.ext rfl hX.symm⟩
  let y := ((Real.exp x - 1) / (Real.exp x + 1)) ^ 2
  have hy : stripY x = (y : ℂ) := by
    unfold y stripY
    simp only [Complex.ofReal_pow, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_add,
      Complex.ofReal_one, Complex.ofReal_exp]
  have h := stripY_norm_lt (X := x) (by simp [Real.pi_pos])
  rw [hy, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ y from sq_nonneg _)] at h
  exact ⟨y, ⟨sq_nonneg _, h⟩, hy⟩

/-- Inverting the Cayley transform of a square root gives a preimage in the strip. -/
theorem stripY_cover {Y : ℂ} (hY : ‖Y‖ < 1) :
    ∃ X : ℂ, |X.im| < Real.pi / 2 ∧ stripY X = Y := by
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq Y (show 0 < 2 by decide)
  have hnorm : Complex.normSq w < 1 := by
    rwa [Complex.normSq_eq_norm_sq, ← norm_pow, hw]
  have hden : (1 : ℂ) - w ≠ 0 := by
    intro h
    rw [← sub_eq_zero.mp h, map_one] at hnorm
    exact lt_irrefl _ hnorm
  let z := (1 + w) / (1 - w)
  have hpos : 0 < z.re := by
    unfold z
    rw [Complex.div_re, ← add_div, Complex.add_re, Complex.sub_re,
      Complex.add_im, Complex.sub_im, Complex.one_re, Complex.one_im]
    apply div_pos _ (Complex.normSq_pos.mpr hden)
    rw [Complex.normSq_apply] at hnorm
    nlinarith only [hnorm]
  have hz : z ≠ 0 := by
    intro h
    rw [h, Complex.zero_re] at hpos
    exact lt_irrefl _ hpos
  have hz1 : z + 1 ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    rw [Complex.add_re, Complex.one_re, Complex.zero_re] at this
    linarith
  refine ⟨Complex.log z, ?_, ?_⟩
  · rw [Complex.log_im, Complex.abs_arg_lt_pi_div_two_iff]
    exact Or.inl hpos
  · rw [stripY, Complex.exp_log hz, ← hw]
    congr 1
    rw [div_eq_iff hz1]
    unfold z
    field_simp
    ring

end Magnetization
