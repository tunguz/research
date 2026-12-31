import Ising.Shared.Foundations.Prelude

/-!
# Supporting lines for the strip growth function
-/

namespace Magnetization.Certificate.Tangents

noncomputable section

open Real

/-- The affine support at the angular coordinate `2 * arctan p`. -/
def tangent (p v : ℝ) : ℝ :=
  0.99 * (2 * Real.artanh (Real.sqrt (2*p^2 / (1+p^2))) +
    Real.sqrt (2*(1+p^2)) / (1-p^2) * (v - 2 * Real.arctan p))

/- A logarithmic form smooth even at zero. The apparent singularity
   in the derivative of arcosh disappears after the change of variable. -/
private def s (x : ℝ) : ℝ := √2 * sin (x / 2)
private def growth (x : ℝ) : ℝ := log (1 + s x) - log (1 - s x)
private def slope (x : ℝ) : ℝ := √2 * cos (x / 2) / cos x

private lemma cos_pos {x : ℝ} (hx : x ∈ Set.Ico (0:ℝ) (π / 2)) : 0 < cos x :=
  cos_pos_of_mem_Ioo ⟨by linarith [hx.1, pi_pos], hx.2⟩

private lemma s_sq (x : ℝ) : 1 - s x ^ 2 = cos x := by
  have h : cos x = cos (x / 2) ^ 2 - sin (x / 2) ^ 2 := by
    have h := cos_two_mul' (x / 2)
    rw [show 2 * (x / 2) = x by ring] at h
    exact h
  rw [s, mul_pow, sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  linarith [sin_sq_add_cos_sq (x / 2)]

private lemma s_mem {x : ℝ} (hx : x ∈ Set.Ico (0:ℝ) (π / 2)) : s x ∈ Set.Ico (0:ℝ) 1 := by
  refine ⟨mul_nonneg (sqrt_nonneg _) (sin_nonneg_of_nonneg_of_le_pi
    (by linarith [hx.1]) (by linarith [hx.2, pi_pos])), ?_⟩
  nlinarith [s_sq x, cos_pos hx]

private lemma growth_eq {x : ℝ} (hx : x ∈ Set.Ico (0:ℝ) (π / 2)) :
    growth x = 2 * artanh (s x) := by
  obtain ⟨ha, hb⟩ := s_mem hx
  rw [growth, artanh_eq_half_log ⟨by linarith, hb.le⟩,
    log_div (by linarith : 1 + s x ≠ 0) (by linarith : 1 - s x ≠ 0)]
  ring

private lemma growth_eq_arcosh {x : ℝ} (hx : x ∈ Set.Ico (0:ℝ) (π / 2)) :
    growth x = 2 * arcosh (√(1 / cos x)) := by
  obtain ⟨ha, hb⟩ := s_mem hx
  have h : cosh (artanh (s x)) = √(1 / cos x) := by
    rw [cosh_artanh ⟨by linarith, hb⟩, s_sq, sqrt_div zero_le_one, sqrt_one]
  rw [growth_eq hx, ← h, arcosh_cosh (artanh_nonneg ha)]

private lemma growth_deriv {x : ℝ} (hx : x ∈ Set.Ico (0:ℝ) (π / 2)) :
    HasDerivAt growth (slope x) x := by
  obtain ⟨ha, hb⟩ := s_mem hx
  have hp : 0 < 1 + s x := by linarith
  have hm : 0 < 1 - s x := by linarith
  have hd : HasDerivAt s (√2 * (cos (x / 2) * (1/2))) x :=
    (((hasDerivAt_id' x).div_const 2).sin.const_mul (√2))
  have hp' := (hd.const_add 1).log hp.ne'
  have hm' := (hd.const_sub 1).log hm.ne'
  have he : slope x = √2 * (cos (x / 2) * (1/2)) / (1 + s x) -
      -(√2 * (cos (x / 2) * (1/2))) / (1 - s x) := by
    rw [slope, ← s_sq x, show 1 - s x ^ 2 = (1 + s x) * (1 - s x) by ring]
    field_simp
    ring
  rw [he]
  exact hp'.sub hm'

private lemma slope_pos {x : ℝ} (hx : x ∈ Set.Ico (0:ℝ) (π / 2)) : 0 < slope x := by
  have hc := cos_pos hx
  have hh := cos_pos (show x / 2 ∈ Set.Ico (0:ℝ) (π / 2) from
    ⟨by linarith [hx.1], by linarith [hx.2, pi_pos]⟩)
  unfold slope
  positivity

private lemma slope_sq {x : ℝ} (hx : x ∈ Set.Ico (0:ℝ) (π / 2)) :
    slope x ^ 2 = (1 / cos x) ^ 2 + 1 / cos x := by
  have hc := cos_pos hx
  have h : cos x = 2 * cos (x / 2) ^ 2 - 1 := by
    have h := cos_two_mul (x / 2)
    rw [show 2 * (x / 2) = x by ring] at h
    exact h
  rw [slope, div_pow, mul_pow, sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  field_simp
  linarith

private lemma slope_mono : MonotoneOn slope (Set.Ico (0:ℝ) (π / 2)) := by
  intro x hx y hy hxy
  have h := one_div_le_one_div_of_le (cos_pos hy)
    (cos_le_cos_of_nonneg_of_le_pi hx.1 (by linarith [hy.2, pi_pos]) hxy)
  rw [← sq_le_sq₀ (slope_pos hx).le (slope_pos hy).le, slope_sq hx, slope_sq hy]
  have hc := cos_pos hx
  exact add_le_add (pow_le_pow_left₀ (by positivity) h 2) h

private lemma secant {x y : ℝ} (hx : x ∈ Set.Ico (0:ℝ) (π / 2))
    (hy : y ∈ Set.Ico (0:ℝ) (π / 2)) (h : x < y) :
    slope x * (y - x) ≤ growth y - growth x ∧ growth y - growth x ≤ slope y * (y - x) := by
  have hmem {t : ℝ} (ht : t ∈ Set.Icc x y) : t ∈ Set.Ico (0:ℝ) (π / 2) :=
    ⟨hx.1.trans ht.1, ht.2.trans_lt hy.2⟩
  obtain ⟨c, hc, hd⟩ := exists_hasDerivAt_eq_slope growth slope h
    (fun _ ht => (growth_deriv (hmem ht)).continuousAt.continuousWithinAt)
    (fun _ ht => growth_deriv (hmem (Set.Ioo_subset_Icc_self ht)))
  have hc' := hmem (Set.Ioo_subset_Icc_self hc)
  rw [← (eq_div_iff (sub_pos.mpr h).ne').mp hd]
  exact ⟨mul_le_mul_of_nonneg_right (slope_mono hx hc' hc.1.le) (sub_nonneg.mpr h.le),
    mul_le_mul_of_nonneg_right (slope_mono hc' hy hc.2.le) (sub_nonneg.mpr h.le)⟩

private lemma support {x y : ℝ} (hx : x ∈ Set.Ico (0:ℝ) (π / 2))
    (hy : y ∈ Set.Ico (0:ℝ) (π / 2)) :
    growth x + slope x * (y - x) ≤ growth y := by
  rcases lt_trichotomy x y with h | h | h
  · linarith [(secant hx hy h).1]
  · simp [h]
  · linarith [(secant hy hx h).2]

private lemma cos_angle (p : ℝ) :
    cos (2 * arctan p) = (1 - p ^ 2) / (1 + p ^ 2) := by
  rw [cos_two_mul, cos_arctan, div_pow, sq_sqrt (by positivity)]
  field_simp
  ring

private lemma slope_angle {p : ℝ} (hp : p ∈ Set.Ico (0:ℝ) 1)
    (hx : 2 * arctan p ∈ Set.Ico (0:ℝ) (π / 2)) :
    slope (2 * arctan p) = √(2 * (1 + p ^ 2)) / (1 - p ^ 2) := by
  have hpos : 0 < 1 - p ^ 2 := by nlinarith [hp.1, hp.2]
  rw [← sq_eq_sq₀ (slope_pos hx).le (by positivity), div_pow, sq_sqrt (by positivity),
    slope_sq hx, cos_angle]
  field_simp
  ring

/-- Each affine line in the tangent table is a lower bound over the entire
    half-strip, including the origin. -/
theorem tangent_le {p v : ℝ} (hp : p ∈ Set.Ico (0:ℝ) 1)
    (hv : v ∈ Set.Ico (0:ℝ) (π / 2)) :
    tangent p v ≤ 0.99 * (2 * Real.arcosh (Real.sqrt (1 / Real.cos v))) := by
  have hx : 2 * arctan p ∈ Set.Ico (0:ℝ) (π / 2) := by
    refine ⟨by linarith [arctan_nonneg.mpr hp.1], ?_⟩
    have h := arctan_lt_arctan_iff.mpr hp.2
    rw [arctan_one] at h
    linarith
  have hs : √(2 * p ^ 2 / (1 + p ^ 2)) = s (2 * arctan p) := by
    apply (sqrt_eq_iff_eq_sq (by positivity) (s_mem hx).1).mpr
    have hc := s_sq (2 * arctan p)
    rw [cos_angle] at hc
    rw [show 2 * p ^ 2 / (1 + p ^ 2) = 1 - (1 - p ^ 2) / (1 + p ^ 2) by field_simp; ring]
    linarith
  rw [tangent, hs, ← growth_eq hx, ← slope_angle hp hx, ← growth_eq_arcosh hv]
  exact mul_le_mul_of_nonneg_left (support hx hv) (by norm_num)

open Complex.HadamardThreeLines

/-- Clipping the line supremum at one gives a nonnegative logarithmic
    profile and also covers the identically zero function. -/
def profile (f : ℂ → ℂ) (j x : ℝ) : ℝ :=
  log (max 1 (sSupNormIm f x)) / j

lemma profile_nonneg {f : ℂ → ℂ} {j x : ℝ} (hj : 0 < j) : 0 ≤ profile f j x :=
  div_nonneg (log_nonneg (le_max_left _ _)) hj.le

theorem norm_le_profile {f : ℂ → ℂ} {j : ℝ} (hj : 0 < j)
    (hb : BddAbove ((norm ∘ f) '' verticalClosedStrip 0 (π / 2)))
    {z : ℂ} (hz : z.re ∈ Set.Icc (0:ℝ) (π / 2)) :
    ‖f z‖ ≤ exp (j * profile f j z.re) := by
  have h : 0 < max 1 (sSupNormIm f z.re) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  rw [profile, mul_div_cancel₀ _ hj.ne', exp_log h]
  refine le_trans ?_ (le_max_right _ _)
  exact le_csSup (hb.mono (Set.image_mono
    (Set.preimage_mono (Set.singleton_subset_iff.mpr hz)))) ⟨z, rfl, rfl⟩

theorem profile_le {f : ℂ → ℂ} {j x H : ℝ} (hj : 0 < j) (hH : 0 ≤ H)
    (hx : ∀ z : ℂ, z.re = x → ‖f z‖ ≤ exp (j * H)) : profile f j x ≤ H := by
  have h : 0 < max 1 (sSupNormIm f x) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  rw [profile, div_le_iff₀ hj, mul_comm H, log_le_iff_le_exp h]
  refine max_le (one_le_exp_iff.mpr (mul_nonneg hj.le hH)) ?_
  refine csSup_le ⟨_, (x:ℂ), Complex.ofReal_re x, rfl⟩ ?_
  rintro _ ⟨z, hz, rfl⟩
  exact hx z hz

/-- Apply the three-lines theorem to every closed substrip. The coordinate
    is the real part, after rotating the paper's horizontal strip. -/
theorem convex_profile {f : ℂ → ℂ} {j : ℝ} (hj : 0 < j)
    (hd : DiffContOnCl ℂ f (verticalStrip 0 (π / 2)))
    (hb : BddAbove ((norm ∘ f) '' verticalClosedStrip 0 (π / 2))) :
    ConvexOn ℝ (Set.Icc 0 (π / 2)) (profile f j) := by
  apply LinearOrder.convexOn_of_lt (convex_Icc _ _)
  intro x hx y hy hxy a b ha hb' hab
  simp only [smul_eq_mul]
  apply profile_le hj (add_nonneg (mul_nonneg ha.le (profile_nonneg hj))
    (mul_nonneg hb'.le (profile_nonneg hj)))
  intro z hz
  have hd' := hd.mono (show verticalStrip x y ⊆ verticalStrip 0 (π / 2) from
    Set.preimage_mono (Set.Ioo_subset_Ioo hx.1 hy.2))
  have hbd := hb.mono (Set.image_mono
    (show verticalClosedStrip x y ⊆ verticalClosedStrip 0 (π / 2) from
      Set.preimage_mono (Set.Icc_subset_Icc hx.1 hy.2)))
  have hz' : z ∈ verticalClosedStrip x y := by
    change x ≤ z.re ∧ z.re ≤ y
    constructor
    · nlinarith [congrArg (fun t : ℝ => t * x) hab]
    · nlinarith [congrArg (fun t : ℝ => t * y) hab]
  have hbound : ∀ t ∈ Set.Icc (0:ℝ) (π / 2), ∀ w ∈ Complex.re ⁻¹' {t},
      ‖f w‖ ≤ exp (j * profile f j t) := by
    intro t ht w hw
    change w.re = t at hw
    subst t
    exact norm_le_profile hj hb ht
  have hratio : (z.re - x) / (y - x) = b := by
    rw [div_eq_iff (sub_pos.mpr hxy).ne']
    linarith [congrArg (fun t : ℝ => t * x) hab]
  refine (norm_le_interp_of_mem_verticalClosedStrip' hxy hz' hd' hbd
    (hbound x hx) (hbound y hy)).trans ?_
  rw [hratio, show 1 - b = a by linarith, ← exp_mul, ← exp_mul, ← exp_add]
  apply le_of_eq
  congr 1
  ring

end

end Magnetization.Certificate.Tangents
