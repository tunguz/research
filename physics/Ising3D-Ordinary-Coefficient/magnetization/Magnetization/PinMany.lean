import Magnetization.Mobius
import Magnetization.PinRatio

/-! Normalize pinned partition sums and recover the field comparison in
Section 3 when at least one other positive field survives deletion. -/

namespace Magnetization

section Normalize
variable {K : Type*} [Field K] {A : K}

private theorem pin_denom (hA : A ≠ 0) (B u : K) :
    1 + u * (B/A) = (A + u*B) / A := by
  rw [add_div, div_self hA, mul_div_assoc]

private theorem pin_difference (hA : A ≠ 0) (B u : K) :
    (1 - u * (B/A)) / (1 + u * (B/A)) = (A - u*B) / (A + u*B) := by
  rw [pin_denom hA, ← div_div_div_cancel_right₀ hA (A-u*B) (A+u*B),
    sub_div A (u*B) A, div_self hA, mul_div_assoc]

private theorem pin_quotient (hA : A ≠ 0) (B C D u : K) :
    (C/A + u * (D/A)) / (1 + u * (B/A)) = (C + u*D) / (A + u*B) := by
  rw [pin_denom hA, ← mul_div_assoc, ← add_div, div_div_div_cancel_right₀ hA]
end Normalize

/-- The four sums are the partition sums with the chosen site fixed to
plus or minus (A and B), and the same sums with a spin inserted (C and D).
The subscript zero denotes their values with phases removed. -/
theorem pin_many {A B C D A₀ B₀ C₀ D₀ w : ℂ}
    (hA : A ≠ 0) (ha : 0 < A₀.re) (hb : 0 < B₀.re)
    (hAr : star A₀ = A₀) (hBr : star B₀ = B₀)
    (hCr : star C₀ = C₀) (hDr : star D₀ = D₀)
    (hw : 0 < ‖w‖) (hw' : ‖w‖ < 1)
    (hpin : 0 ≤ (C₀/A₀).re ∧ (C₀/A₀).re ≤ (C/A).re)
    (hv : 0 ≤ ((A₀-B₀)/(A₀+B₀)).re)
    (ho : 0 ≤ ((C₀+D₀)/(A₀+B₀)).re)
    (hneq : ∀ u : ℂ, ‖u‖ = 1 → A + u*B ≠ 0)
    (hvbd : ∀ u : ℂ, ‖u‖ = 1 →
      ((A₀-B₀)/(A₀+B₀)).re ≤ ((A-u*B)/(A+u*B)).re)
    (hobd : ∀ u : ℂ, ‖u‖ = 1 →
      ((C₀+D₀)/(A₀+B₀)).re ≤ ((C+u*D)/(A+u*B)).re)
    (hnegr : A₀ - B₀ ≠ 0) :
    A + w*B ≠ 0 ∧ 0 ≤ ((C₀ + ‖w‖*D₀)/(A₀+‖w‖*B₀)).re ∧
      ((C₀ + ‖w‖*D₀)/(A₀+‖w‖*B₀)).re ≤ ((C+w*D)/(A+w*B)).re := by
  obtain ⟨a, rfl⟩ := Complex.conj_eq_iff_real.mp hAr
  obtain ⟨b, rfl⟩ := Complex.conj_eq_iff_real.mp hBr
  obtain ⟨c, rfl⟩ := Complex.conj_eq_iff_real.mp hCr
  obtain ⟨d, rfl⟩ := Complex.conj_eq_iff_real.mp hDr
  simp only [← Complex.ofReal_mul, ← Complex.ofReal_add, ← Complex.ofReal_sub,
    ← Complex.ofReal_div, Complex.ofReal_re, ne_eq, Complex.ofReal_eq_zero] at ha hb hpin hv ho hvbd hobd hnegr ⊢
  have hqn : 0 ≤ b/a := by positivity
  have hqs : b/a < 1 := by
    rw [div_lt_one ha]
    rw [le_div_iff₀ (by positivity), zero_mul] at hv
    exact sub_pos.mp (lt_of_le_of_ne hv (Ne.symm hnegr))
  have hq : ‖B/A‖ ≤ b/a := by
    apply pin_ratio hqn hqs
    intro u hu
    constructor
    · rw [pin_denom hA]
      exact div_ne_zero (hneq u hu) hA
    · have he : (1 - b/a) / (1+b/a) = (a-b)/(a+b) := by
        simpa only [one_mul] using pin_difference ha.ne' b 1
      rw [pin_difference hA, he]
      exact hvbd u hu
  have hreal : (c/a + d/a) / (1+b/a) = (c+d)/(a+b) := by
    simpa only [one_mul] using pin_quotient ha.ne' b c d 1
  have hbound : ∀ u : ℂ, ‖u‖ = 1 →
      (c/a + d/a) / (1+b/a) ≤ ((C/A + u*(D/A))/(1+u*(B/A))).re := by
    intro u hu
    rw [hreal, pin_quotient hA]
    exact hobd u hu
  obtain ⟨hden, hle⟩ := pin_interpolation hw hw' rfl hqn hqs hq hpin.2 hbound
  have hnonneg := pin_real (b₀ := d/a) hw hw' hqn hpin.1 (hreal.symm ▸ ho)
  rw [pin_denom hA] at hden
  rw [pin_quotient ha.ne', pin_quotient hA] at hle
  rw [pin_quotient ha.ne'] at hnonneg
  exact ⟨fun h ↦ hden (by rw [h, zero_div]), hnonneg, hle⟩

end Magnetization
