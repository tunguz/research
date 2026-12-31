import Magnetization.PinRatio

/-! Reduction of the single positive field case by spin-flip symmetry. -/

namespace Magnetization

/-- In the single-field case the two pinned sums are conjugate up to
a common phase. The same phase occurs with opposite sign for the spin
insertion. After dividing by the positive-spin sum the comparison is
the scalar inequality `pin_single`. -/
theorem pin_one {A B C D A₀ B₀ C₀ D₀ w p : ℂ}
    (hA : A ≠ 0) (ha : 0 < A₀.re) (hw : 0 < ‖w‖) (hw' : ‖w‖ < 1)
    (hpin : 0 ≤ (C₀/A₀).re ∧ (C₀/A₀).re ≤ (C/A).re)
    (hp : ‖p‖ = 1) (hb : B = p * star A) (hd : D = -(p * star C))
    (hbr : B₀ = A₀) (hdr : D₀ = -C₀) :
    A + w*B ≠ 0 ∧ 0 ≤ ((C₀ + ‖w‖*D₀)/(A₀+‖w‖*B₀)).re ∧
    ((C₀ + ‖w‖*D₀)/(A₀+‖w‖*B₀)).re ≤ ((C+w*D)/(A+w*B)).re := by
  have hq : ‖B / A‖ = 1 := by
    rw [hb, norm_div, norm_mul, norm_star, hp, one_mul, div_self (norm_ne_zero_iff.mpr hA)]
  obtain ⟨hn, hle⟩ := pin_single hw hw' rfl hq hpin.1 hpin.2
  have hden : A + w * B = (1 + w * (B / A)) * A := by
    rw [add_mul, one_mul, mul_assoc, div_mul_cancel₀ _ hA]
  have hnum : C + w * D = (C/A - w * (B/A) * star (C/A)) * A := by
    rw [star_div₀, hb, hd]
    have hstar : star A ≠ 0 := by simpa using hA
    field_simp
    ring
  have hreal : ((C₀ + ‖w‖*D₀)/(A₀+‖w‖*B₀)).re =
      (C₀/A₀).re * ((1-‖w‖)/(1+‖w‖)) := by
    have hA₀ : A₀ ≠ 0 := fun h ↦ by simp [h] at ha
    rw [hdr, hbr, ← Complex.re_mul_ofReal, Complex.ofReal_div, Complex.ofReal_sub,
      Complex.ofReal_add, Complex.ofReal_one, ← mul_div_assoc]
    congr 1
    rw [show C₀ + (‖w‖ : ℂ) * -C₀ = (C₀ / A₀ * (1 - (‖w‖ : ℂ))) * A₀ by
      field_simp; ring, show A₀ + (‖w‖ : ℂ) * A₀ = (1 + (‖w‖ : ℂ)) * A₀ by ring,
      mul_div_mul_right _ _ hA₀]
  rw [hden, hnum, mul_div_mul_right _ _ hA, hreal]
  exact ⟨mul_ne_zero hn hA, mul_nonneg hpin.1
    (div_nonneg (sub_nonneg.mpr hw'.le) (by positivity)), hle⟩

end Magnetization
