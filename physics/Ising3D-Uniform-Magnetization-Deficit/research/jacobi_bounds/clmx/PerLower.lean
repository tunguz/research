import PerScale
import PerUniform
import PerMean
import PerCosh

/-! A nonvanishing finite-size gap at zero field. Only the upper
comparison is used at H, and only the sign is used at 2rH. -/

namespace Ising3D.Per
open Filter Real IsingI.Magnetic
open scoped Topology

private theorem total_increment (n : ℕ) [NeZero n] (h : ℝ) :
    lp n h - lp n 0 = (n : ℝ)^3 * (pressure h n - pressure 0 n) := by
  have hn := NeZero.pos n
  simp only [pressure, dite_eq_right hn.ne', pres]
  field_simp

/-- A positive lower bound on the total pressure excess. -/
theorem positive_gap {p : ℝ → ℝ} {C : ℝ}
    (hp : ∀ h, Tendsto (pressure h) atTop (𝓝 (p h)))
    (hs : ∀ h n, 0 < n → p h ≤ pressure h n)
    (hu : ∀ᶠ n : ℕ in atTop, ∀ h, pressure h n - p h ≤ C / (n : ℝ)^3) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, c / (n : ℝ)^3 ≤ pressure 0 n - p 0 := by
  obtain ⟨H,M,a,hM,ha,hH,hcal,hratio⟩ := field_scales
  let B := C + (M+1)
  obtain ⟨r,hr,hr2,hsep⟩ := separate ha hM B
  obtain ⟨b,hb,hb'⟩ := exists_between hsep
  refine ⟨b - (2*r)^2 * exp B, sub_pos.mpr hb, ?_⟩
  have hbulk := bulk_bounds (p := p) (fun h _ => hp h)
  filter_upwards [eventually_gt_atTop 0, hu, hH,
    hcal.eventually_lt_const (lt_add_one M), (hratio r hr).eventually_const_lt hb']
    with n hn hupper hpos hm hsmall
  let _ : NeZero n := ⟨hn.ne'⟩
  have hv : 0 < (n : ℝ)^3 := by positivity
  have hfull : lp n (H n) - lp n 0 ≤ B := by
    rw [total_increment]
    have u := (le_div_iff₀ hv).mp (hupper (H n))
    have l := mul_le_mul_of_nonneg_left (hs 0 n hn) hv.le
    have q := mul_le_mul_of_nonneg_left (hbulk (H n) hpos.le).2 hv.le
    unfold B
    linarith only [u,l,q,hm]
  have hquad : lp n (2*r*H n) - lp n 0 ≤ (2*r)^2 * exp B := by
    apply (lp_scale_le n (H n) (2*r) (by positivity) hr2).trans
    exact mul_le_mul_of_nonneg_left
      ((sub_le_self _ zero_le_one).trans (exp_le_exp.mpr hfull)) (sq_nonneg _)
  have hsec := (hbulk (2*r*H n) (by positivity)).1
  rw [show 2*r*H n/2 = r*H n by ring] at hsec
  have hlow := hsmall.trans_le (mul_le_mul_of_nonneg_left hsec hv.le)
  have hsign := mul_le_mul_of_nonneg_left (hs (2*r*H n) n hn) hv.le
  rw [total_increment] at hquad
  apply (div_le_iff₀ hv).mpr
  linarith only [hlow,hsign,hquad]

end Ising3D.Per
#print axioms Ising3D.Per.positive_gap
