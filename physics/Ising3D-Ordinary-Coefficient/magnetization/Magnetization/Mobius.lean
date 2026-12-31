import Magnetization.DiskMinimum

/-!
# Interpolation between pinning and deletion in a single field

For a site with activity `w`, divide the two pinned contributions by
the positive-spin contribution. The magnetization at a test site is
then `(a + w b) / (1 + w q)`. The same interpolation coefficient works
for the complex field and for the corresponding real field.
-/

namespace Magnetization

private theorem pin_den_ne {u q : ℂ} (hu : ‖u‖ ≤ 1) (hq : ‖q‖ < 1) :
    1 + u * q ≠ 0 := by
  have h : ‖u * q‖ < 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hu).trans_lt hq
  intro he
  rw [show u * q = -1 by linear_combination he, norm_neg, norm_one] at h
  exact lt_irrefl _ h

private theorem pin_identity {q a b w u : ℂ} {α : ℝ}
    (hw : 1 + w * q ≠ 0)
    (hu : 1 + u * q ≠ 0)
    (h : u * ((α : ℂ) - ((1 - α : ℝ) : ℂ) * w * q) = w) :
    (a + w * b) / (1 + w * q) =
      ((1 - α : ℝ) : ℂ) * a + (α : ℂ) * ((a + u * b) / (1 + u * q)) := by
  push_cast at h ⊢
  rw [← mul_div_assoc, add_div' _ _ _ hu, div_eq_div_iff hw hu]
  linear_combination (a * q - b) * h

/-- The scalar interpolation step in Section 3, for two or more nonzero real
field components. The target value is an affine combination of the real
pinned value and the real value after deleting the field. -/
theorem pin_interpolation {q a b w : ℂ} {q₀ a₀ b₀ r : ℝ}
    (hr : 0 < r) (hr' : r < 1) (hw : ‖w‖ = r)
    (hqn : 0 ≤ q₀) (hqs : q₀ < 1) (hq : ‖q‖ ≤ q₀)
    (ha : a₀ ≤ a.re)
    (hb : ∀ u : ℂ, ‖u‖ = 1 → (a₀ + b₀) / (1 + q₀) ≤ ((a + u * b) / (1 + u * q)).re) :
    1 + w * q ≠ 0 ∧ (a₀ + r * b₀) / (1 + r * q₀) ≤ ((a + w * b) / (1 + w * q)).re := by
  let α := r * (1 + q₀) / (1 + r * q₀)
  have hα : 0 < α := by unfold α; positivity
  have hα' : α < 1 := by
    unfold α
    rw [div_lt_one (by positivity)]
    linarith
  have hαr : α - (1 - α) * r * q₀ = r := by
    unfold α
    field_simp
    ring
  let d := (α : ℂ) - ((1 - α : ℝ) : ℂ) * w * q
  have hd : r ≤ ‖d‖ := by
    refine le_trans ?_ (norm_sub_norm_le _ _)
    rw [Complex.norm_real, Real.norm_of_nonneg hα.le, norm_mul, norm_mul, hw,
      Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hα'.le)]
    exact hαr.symm.le.trans (sub_le_sub_left (mul_le_mul_of_nonneg_left hq
      (mul_nonneg (sub_nonneg.mpr hα'.le) hr.le)) _)
  have hd0 : d ≠ 0 := norm_pos_iff.mp (hr.trans_le hd)
  have hu : ‖w / d‖ ≤ 1 := by
    rw [norm_div, hw, div_le_one (hr.trans_le hd)]
    exact hd
  have hw0 := pin_den_ne (hw.le.trans hr'.le) (hq.trans_lt hqs)
  have hu0 := pin_den_ne hu (hq.trans_lt hqs)
  have hreal : (a₀ + r * b₀) / (1 + r * q₀) =
      (1 - α) * a₀ + α * ((a₀ + b₀) / (1 + q₀)) := by
    unfold α
    field_simp
    ring
  refine ⟨hw0, ?_⟩
  rw [hreal, pin_identity hw0 hu0 (div_mul_cancel₀ _ hd0), Complex.add_re,
    Complex.re_ofReal_mul, Complex.re_ofReal_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hα'.le))
    (mul_le_mul_of_nonneg_left (disk_lower_bound (hq.trans_lt hqs) hb hu) hα.le)

end Magnetization
