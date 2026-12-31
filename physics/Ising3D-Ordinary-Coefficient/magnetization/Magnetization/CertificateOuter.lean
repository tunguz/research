import Magnetization.CertificateDerivative
import Magnetization.CertificateEndpoint

/-!
# The comparison on the outer circle

Dividing the transformed polynomial by the sixth power of the positive
coordinate separates an increasing polynomial in the reciprocal coordinate
from a strictly increasing polynomial in the coordinate itself.
-/

noncomputable section

namespace Magnetization.Certificate.Outer
open Set Real

def P (s : ℝ) : ℝ :=
  (25 + 144 * s^2) * m s ^ 4 - (100 * (1 + s) - 13 * s * m s ^ 2)^2

def low (x : ℝ) : ℝ :=
  2625681 * x^6 + 2300459546 * x^5 + 19599193116 * x^4 + 69188015936 * x^3 +
    127367601286 * x^2 + 120063382132 * x + 28510512092

def high (x : ℝ) : ℝ :=
  55367155408 * x + 59717472143 * x^2 + 23723117438 * x^3 + 3360844800 * x^4

/-- The seven positive and four negative coefficients after multiplying
by the common denominator 102400. Here t = s / (1 - s). -/
theorem expansion {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    102400 * P s = s^6 * (1-s)^4 * (low ((1-s)/s) - high (s/(1-s))) := by
  have h₀ := hs.1.ne'
  have h₁ := (sub_pos.mpr hs.2).ne'
  unfold P m low high
  field_simp
  ring

private theorem low_mono : MonotoneOn low (Ioi 0) := by
  intro x hx y _ h
  have hx' : 0 < x := hx
  unfold low
  gcongr

private theorem high_strict : StrictMonoOn high (Ioi 0) := by
  intro x hx y _ h
  have hx' : 0 < x := hx
  unfold high
  gcongr

private theorem normalized_strict :
    StrictAntiOn (fun s : ℝ ↦ low ((1-s)/s) - high (s/(1-s))) (Ioo 0 1) := by
  intro x hx y hy h
  have h₁ := sub_pos.mpr hx.2
  have h₂ := sub_pos.mpr hy.2
  have hlow : low ((1-y)/y) ≤ low ((1-x)/x) := low_mono (by exact div_pos h₂ hy.1) (by exact div_pos h₁ hx.1)
    ((div_le_div_iff₀ hy.1 hx.1).2 (by linarith))
  have hhigh : high (x/(1-x)) < high (y/(1-y)) := high_strict (by exact div_pos hx.1 h₁) (by exact div_pos hy.1 h₂)
    ((div_lt_div_iff₀ h₁ h₂).2 (by linarith))
  dsimp
  linarith only [hlow, hhigh]

/-- There is at most one zero of the polynomial inside the unit interval. -/
theorem root_unique {x y : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (hy : y ∈ Ioo (0 : ℝ) 1)
    (px : P x = 0) (py : P y = 0) : x = y := by
  have aux {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (hp : P s = 0) :
      low ((1-s)/s) - high (s/(1-s)) = 0 := by
    have e := expansion hs
    rw [hp, mul_zero] at e
    exact (mul_eq_zero.mp e.symm).resolve_left
      (mul_ne_zero (pow_ne_zero _ hs.1.ne') (pow_ne_zero _ (sub_pos.mpr hs.2).ne'))
  exact normalized_strict.injOn hx hy ((aux hx px).trans (aux hy py).symm)

/-- The derivative of the difference after multiplication by 2√(s(1+s)). -/
def slope (s : ℝ) : ℝ :=
  m s - 10 * √((1+s) / (13*s + √(25 + 144*s^2)))

lemma root_of_slope {s : ℝ} (hs : 0 < s) (he : slope s = 0) : P s = 0 := by
  have hd : 0 < 13*s + √(25 + 144*s^2) := by positivity
  have hq := congrArg (fun z : ℝ ↦ z^2) (sub_eq_zero.mp he)
  rw [mul_pow, Real.sq_sqrt (by positivity)] at hq
  rw [← mul_div_assoc, eq_div_iff hd.ne'] at hq
  have H : 100*(1+s) - 13*s*m s^2 = √(25 + 144*s^2)*m s^2 := by
    linarith only [hq]
  rw [P, H, mul_pow, Real.sq_sqrt (by positivity)]
  ring

lemma slope_zero : 0 < slope 0 := by
  have e : √(25 : ℝ) = 5 := by
    rw [show (25 : ℝ) = 5^2 by norm_num, Real.sqrt_sq (by norm_num)]
  unfold slope m
  norm_num [e]
  have h : √((1 : ℝ) / 5) < 179 / 400 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  norm_num at h
  linarith

lemma slope_one : slope 1 < 0 := by
  have e : √(169 : ℝ) = 13 := by
    rw [show (169 : ℝ) = 13^2 by norm_num, Real.sqrt_sq (by norm_num)]
  unfold slope m
  norm_num [e]
  have h : (47 : ℝ) / 400 < √(2 / 26) := Real.lt_sqrt_of_sq_lt (by norm_num)
  norm_num at h
  linarith

lemma continuousOn_slope : ContinuousOn slope (Icc 0 1) := by
  intro x hx
  have hx0 := hx.1
  apply ContinuousAt.continuousWithinAt
  unfold slope m
  fun_prop (disch := positivity)

/-- The signs at the endpoints and the one-root bound prohibit a second
crossing, from negative back to positive. -/
private theorem no_reversal {x y : ℝ} (hx : 0 < x) (hxy : x < y) (hy : y < 1)
    (hx' : slope x < 0) (hy' : 0 < slope y) : False := by
  have x1 := hxy.trans hy
  have y0 := hx.trans hxy
  obtain ⟨u, hu, hu'⟩ := intermediate_value_Ioo' hx.le
    (continuousOn_slope.mono (Icc_subset_Icc le_rfl x1.le))
    (show (0 : ℝ) ∈ Ioo (slope x) (slope 0) from ⟨hx', slope_zero⟩)
  obtain ⟨v, hv, hv'⟩ := intermediate_value_Ioo' hy.le
    (continuousOn_slope.mono (Icc_subset_Icc y0.le le_rfl))
    (show (0 : ℝ) ∈ Ioo (slope 1) (slope y) from ⟨slope_one, hy'⟩)
  exact (hu.2.trans (hxy.trans hv.1)).ne
    (root_unique ⟨hu.1, hu.2.trans x1⟩ ⟨y0.trans hv.1, hv.2⟩
      (root_of_slope hu.1 hu') (root_of_slope (y0.trans hv.1) hv'))

private theorem min_at_endpoint (f : ℝ → ℝ) (hc : ContinuousOn f (Icc 0 1))
    (hd : ∀ s : ℝ, 0 < s → HasDerivAt f (slope s / (2 * √(s*(1+s)))) s)
    (h₀ : 0 ≤ f 0) (h₁ : 0 ≤ f 1) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    0 ≤ f s := by
  rcases hs.1.eq_or_lt with h | hpos
  · rwa [← h]
  rcases hs.2.eq_or_lt with h | hlt
  · rwa [h]
  by_contra! hneg
  obtain ⟨x, hx, hx'⟩ := exists_hasDerivAt_eq_slope f
    (fun t ↦ slope t / (2 * √(t*(1+t)))) hpos
    (hc.mono (Icc_subset_Icc le_rfl hlt.le)) (fun t ht ↦ hd t ht.1)
  obtain ⟨y, hy, hy'⟩ := exists_hasDerivAt_eq_slope f
    (fun t ↦ slope t / (2 * √(t*(1+t)))) hlt
    (hc.mono (Icc_subset_Icc hpos.le le_rfl)) (fun t ht ↦ hd t (hpos.trans ht.1))
  have hx0 := hx.1
  have hy0 := hpos.trans hy.1
  refine no_reversal hx0 (hx.2.trans hy.1) hy.2 ?_ ?_
  · have h : (f s - f 0) / (s - 0) < 0 :=
      div_neg_of_neg_of_pos (sub_neg.mpr (hneg.trans_le h₀)) (sub_pos.mpr hpos)
    rw [← hx'] at h
    have ht := (div_lt_iff₀ (show 0 < 2 * √(x*(1+x)) by positivity)).mp h
    simpa using ht
  · have h : 0 < (f 1 - f s) / (1 - s) :=
      div_pos (sub_pos.mpr (hneg.trans_le h₁)) (sub_pos.mpr hlt)
    rw [← hy'] at h
    exact (div_pos_iff_of_pos_right (by positivity)).mp h

theorem hasDerivAt_difference {s : ℝ} (hs : 0 < s) :
    HasDerivAt (U - L) (slope s / (2 * √(s*(1+s)))) s := by
  have hd := d_pos hs.le
  have hrat : (1+s) / (13*s + √(25 + 144*s^2)) = (s*(1+s)) / (s*d s + s^2) := by
    unfold d
    field_simp
    ring
  have h : slope s / (2 * √(s*(1+s))) =
      m s / (2 * √(s*(1+s))) - 5 / √(s*d s + s^2) := by
    rw [slope, hrat, sqrt_div (by positivity)]
    field_simp
    ring
  rw [h]
  exact (hasDerivAt_U hs).sub (hasDerivAt_L hs)

/-- §5, outer comparison in the real parameter s = sin φ. -/
theorem outer_comparison {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    L s ≤ U s ∧ L s ≤ L 1 ∧ L 1 < 3.31 := by
  have h₁ : L 1 < 3.31 := by rw [L_one]; exact height_bounds.1
  refine ⟨?_, strictMonoOn_L.monotoneOn hs ⟨zero_le_one, le_rfl⟩ hs.2, h₁⟩
  have h₂ : 3.31 < U 1 := by
    unfold U
    rw [sqrt_one, one_mul, show (1:ℝ)+1 = 2 by norm_num, show (2:ℝ)*1-1 = 1 by norm_num,
      mul_one]
    exact height_bounds.2
  have hc : Continuous U :=
    (continuous_const.mul continuous_id.sqrt.arsinh).sub
      ((continuous_const.mul ((continuous_const.mul continuous_id).sub continuous_const)).mul
        (continuous_id.mul (continuous_const.add continuous_id)).sqrt)
  have hf : ContinuousOn (U - L) (Icc (0:ℝ) 1) := hc.continuousOn.sub continuousOn_L
  have hf0 : 0 ≤ (U - L) 0 := by simp [U, L]
  have hf1 : 0 ≤ (U - L) 1 := sub_nonneg.mpr (h₁.trans h₂).le
  apply sub_nonneg.mp
  exact min_at_endpoint (U - L) hf (fun _ h ↦ hasDerivAt_difference h) hf0 hf1 hs

end Magnetization.Certificate.Outer
