import Magnetization.DiskGrowth
import Magnetization.Strip
import Magnetization.StripMap

/-!
# Preserving the real bound at complex temperature

Section 4.3 of the ordinary-coefficient paper. The polynomial prefactor is
absorbed on and above a single horizontal line. Hadamard's theorem then
transfers that bound to all lower heights using the bound at real arguments.
-/

namespace Magnetization

open Real Complex.HadamardThreeLines

private theorem three_lines_exp {d A b : ℝ} (hd : 0 < d) (hA : 0 < A)
    {F : ℂ → ℂ} (hdiff : ∀ z : ℂ, z.re ∈ Set.Icc (0 : ℝ) d → DifferentiableAt ℂ F z)
    (hbdd : ∃ M : ℝ, ∀ z : ℂ, z.re ∈ Set.Icc (0 : ℝ) d → ‖F z‖ ≤ M)
    (h₀ : ∀ z : ℂ, z.re = 0 → ‖F z‖ ≤ A)
    (h₁ : ∀ z : ℂ, z.re = d → ‖F z‖ ≤ A * exp b)
    {z : ℂ} (hz : z.re ∈ Set.Icc (0 : ℝ) d) : ‖F z‖ ≤ A * exp (b * (z.re / d)) := by
  have hdiff' : DiffContOnCl ℂ F (verticalStrip 0 d) := by
    refine DifferentiableOn.diffContOnCl fun w hw ↦ (hdiff w ?_).differentiableWithinAt
    exact closure_minimal (Set.preimage_mono Set.Ioo_subset_Icc_self)
      (isClosed_Icc.preimage Complex.continuous_re) hw
  have hB : BddAbove ((norm ∘ F) '' verticalClosedStrip 0 d) := by
    obtain ⟨M, hM⟩ := hbdd
    refine ⟨M, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    exact hM w hw
  refine (norm_le_interp_of_mem_verticalClosedStrip' (z := z) hd hz hdiff' hB h₀ h₁).trans ?_
  rw [sub_zero, sub_zero, mul_rpow hA.le (exp_pos _).le, ← mul_assoc,
    ← rpow_add hA, sub_add_cancel, rpow_one, ← exp_mul]

private theorem absorb_square {a g d : ℝ} (ha : 0 ≤ a) (hd : 0 < d) (hg : d ≤ g) :
    a ^ 2 * exp (0.99 * 1.001 ^ 2 * a * g) ≤
      (4000 / d) ^ 2 * exp (0.993 * a * g) := by
  have h : a ≤ 4000 / d * exp (a * g / 4000) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hd]
    linarith only [mul_le_mul_of_nonneg_left hg ha, Real.add_one_le_exp (a * g / 4000)]
  calc
    _ ≤ (4000 / d * exp (a * g / 4000)) ^ 2 * exp (0.99 * 1.001 ^ 2 * a * g) := by gcongr
    _ ≤ _ := by
      rw [mul_pow, sq (exp _), mul_assoc, ← exp_add, ← exp_add]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      apply exp_le_exp.mpr
      linarith only [mul_nonneg ha (hd.le.trans hg)]

private theorem strip_rotation (X : ℂ) :
    ∃ u z : ℂ, u * z = X ∧ z.re = |X.im| ∧ ∀ w : ℂ, |(u * w).im| = |w.re| := by
  rcases le_total 0 X.im with h | h
  · refine ⟨Complex.I, -Complex.I * X, ?_, ?_, ?_⟩
    · rw [← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]
    · simp [Complex.mul_re, abs_of_nonneg h]
    · intro w
      simp [Complex.mul_im]
  · refine ⟨-Complex.I, Complex.I * X, ?_, ?_, ?_⟩
    · rw [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
    · simp [Complex.mul_re, abs_of_nonpos h]
    · intro w
      simp [Complex.mul_im]

private theorem small_slope {v d : ℝ} (hv : 0 ≤ v) (hd : 0 < d)
    (hlo : 0.999 * √2 * v ≤ stripGrowth v)
    (hhi : stripGrowth d ≤ 1.001 * √2 * d) :
    0.993 * stripGrowth d * (v / d) ≤ 0.995 * stripGrowth v := by
  rw [← mul_div_assoc, div_le_iff₀ hd]
  linarith only [mul_le_mul_of_nonneg_right hhi hv, mul_le_mul_of_nonneg_right hlo hd.le,
    show 0 ≤ √2 * v * d by positivity]

/-- Pullback to either half strip after a quarter turn. -/
private theorem growth_rotated {u : ℂ} (hu : ∀ w : ℂ, |(u * w).im| = |w.re|)
    {w : ℂ} (hw : w.re ∈ Set.Ico (0 : ℝ) (π / 2)) :
    diskGrowth (stripY (u * w)) = stripGrowth w.re := by
  have h : |(u * w).im| = w.re := by rw [hu, abs_of_nonneg hw.1]
  unfold diskGrowth stripGrowth
  rw [stripY_ratio (h.trans_lt hw.2), ← Real.cos_abs, h]

/-- The upper line and the region above it admit a common bound at exponent 0.993. -/
private theorem large_height {a d L g M : ℝ} (ha : 0 ≤ a) (hd : 0 < d) (hg : d ≤ g)
    (hL : 0 ≤ L)
    (ht : M ≤ L * a ^ 2 * exp (0.99 * 1.001 ^ 2 * a * g)) :
    M ≤ (1 + (4000 / d) ^ 2) * L * exp (0.993 * a * g) := by
  apply ht.trans
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left (absorb_square ha hd hg) hL).trans ?_
  rw [← mul_assoc, mul_comm L]
  gcongr
  linarith

/-- The second termwise bound has the factor `a²` of §4.3. The constant
in the conclusion is absolute, in particular independent of the scale `a`. -/
theorem interpolate_disk :
    ∃ C : ℝ, 0 < C ∧ ∀ {a L : ℝ} {T : ℂ → ℂ}, 0 ≤ a → 0 ≤ L →
      (∀ Y : ℂ, ‖Y‖ < 1 → DifferentiableAt ℂ T Y) →
      (∀ y : ℝ, y ∈ Set.Ico (0 : ℝ) 1 → ‖T y‖ ≤ L) →
      (∀ Y : ℂ, ‖Y‖ < 1 → ‖T Y‖ ≤ L * a ^ 2 * exp (0.99 * 1.001 ^ 2 * a * diskGrowth Y)) →
      ∀ Y : ℂ, ‖Y‖ < 1 → ‖T Y‖ ≤ C * L * exp (0.995 * a * diskGrowth Y) := by
  obtain ⟨d, hd, hdπ, hs⟩ := stripGrowth_small
  have hgd := hs d ⟨hd.le, le_rfl⟩
  have hgd' : d ≤ stripGrowth d := by
    have h : 1 ≤ 0.999 * √2 := by
      nlinarith [sqrt_nonneg 2, sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
    exact (one_mul d).symm.le.trans ((mul_le_mul_of_nonneg_right h hd.le).trans hgd.1)
  let C := 1 + (4000 / d) ^ 2
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C, hC, ?_⟩
  intro a L T ha hL hT hreal hterm Y hY
  rcases hL.eq_or_lt with h | hL'
  · subst L
    simpa using hterm Y hY
  obtain ⟨X, hX, rfl⟩ := stripY_cover hY
  obtain ⟨u, z, rfl, hz, hu⟩ := strip_rotation X
  have hz' : z.re ∈ Set.Ico (0 : ℝ) (π / 2) := by rw [hz]; exact ⟨abs_nonneg _, hX⟩
  let F := fun w : ℂ ↦ T (stripY (u * w))
  have hwide (w : ℂ) (hw : w.re ∈ Set.Ico (0 : ℝ) (π / 2)) :
      |(u * w).im| < π / 2 := by rw [hu, abs_of_nonneg hw.1]; exact hw.2
  have hbound (w : ℂ) (hw : w.re ∈ Set.Ico (0 : ℝ) (π / 2)) :
      ‖F w‖ ≤ L * a ^ 2 * exp (0.99 * 1.001 ^ 2 * a * stripGrowth w.re) := by
    rw [← growth_rotated hu hw]
    exact hterm _ (stripY_norm_lt (hwide w hw))
  rw [growth_rotated hu hz']
  have hd' : d ∈ Set.Ico (0 : ℝ) (π / 2) := ⟨hd.le, hdπ⟩
  rcases le_total d z.re with hv | hv
  · have hgg := hgd'.trans (stripGrowth_mono hd' hz' hv)
    apply (large_height ha hd hgg hL (hbound z hz')).trans
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg hC.le hL)
    exact exp_le_exp.mpr (by linarith only [mul_nonneg ha (hd.le.trans hgg)])
  have hw' {w : ℂ} (hw : w.re ∈ Set.Icc (0 : ℝ) d) :
      w.re ∈ Set.Ico (0 : ℝ) (π / 2) := ⟨hw.1, hw.2.trans_lt hdπ⟩
  have hdiff (w : ℂ) (hw : w.re ∈ Set.Icc (0 : ℝ) d) : DifferentiableAt ℂ F w := by
    have hwπ := hwide w (hw' hw)
    exact (hT _ (stripY_norm_lt hwπ)).comp w
      ((stripY_diff hwπ).comp w (differentiableAt_const _ |>.mul differentiableAt_id))
  have hbdd : ∃ M : ℝ, ∀ w : ℂ, w.re ∈ Set.Icc (0 : ℝ) d → ‖F w‖ ≤ M := by
    refine ⟨L * a ^ 2 * exp (0.99 * 1.001 ^ 2 * a * stripGrowth d), ?_⟩
    intro w hw
    refine (hbound w (hw' hw)).trans ?_
    have hm := stripGrowth_mono (hw' hw) hd' hw.2
    gcongr
  have h₀ (w : ℂ) (hw : w.re = 0) : ‖F w‖ ≤ C * L := by
    obtain ⟨y, hy, he⟩ := stripY_real (X := u * w) (abs_eq_zero.mp (by rw [hu, hw, abs_zero]))
    unfold F
    rw [he]
    exact (hreal y hy).trans (le_mul_of_one_le_left hL (by unfold C; simp [sq_nonneg]))
  have h₁ (w : ℂ) (hw : w.re = d) :
      ‖F w‖ ≤ C * L * exp (0.993 * a * stripGrowth d) := by
    apply large_height ha hd hgd' hL
    simpa only [hw] using hbound w (hw.symm ▸ hd')
  have hthree := three_lines_exp hd (mul_pos hC hL') hdiff hbdd h₀ h₁ (z := z) ⟨hz'.1, hv⟩
  refine hthree.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (mul_nonneg hC.le hL))
  have hsl := small_slope hz'.1 hd (hs _ ⟨hz'.1, hv⟩).1 hgd.2
  linarith only [mul_le_mul_of_nonneg_left hsl ha]

open Polynomial

/-- The estimate in the polynomial notation of the frequency groups. -/
theorem interpolate_polynomial :
    ∃ C : ℝ, 0 < C ∧ ∀ {a L : ℝ} {T : ℝ[X]}, 0 ≤ a → 0 ≤ L →
      (∀ y : ℝ, y ∈ Set.Ico (0 : ℝ) 1 → |T.eval y| ≤ L) →
      (∀ Y : ℂ, ‖Y‖ < 1 → ‖aeval Y T‖ ≤ L * a ^ 2 * exp (0.99 * 1.001 ^ 2 * a * diskGrowth Y)) →
      ∀ Y : ℂ, ‖Y‖ < 1 → ‖aeval Y T‖ ≤ C * L * exp (0.995 * a * diskGrowth Y) := by
  obtain ⟨C, hC, h⟩ := interpolate_disk
  refine ⟨C, hC, ?_⟩
  intro a L T ha hL hreal
  refine h (T := fun Y ↦ aeval Y T) ha hL (fun Y _ ↦ T.differentiable_aeval Y) ?_
  intro y hy
  have he : aeval (y : ℂ) T = (↑(T.eval y) : ℂ) :=
    aeval_algebraMap_apply_eq_algebraMap_eval (R := ℝ) (A := ℂ) y T
  rw [he, Complex.norm_real, Real.norm_eq_abs]
  exact hreal y hy

end Magnetization
