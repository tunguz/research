import Magnetization.CertificateConvex

/-!
# The six supporting lines in Section 5

The signs of the margins suffice. Subtract the angles before bounding them.
The arctangents then have small arguments, and six terms of the positive
series for `artanh` suffice even for the last support. All decimal constants
in the checks below are rational numbers in ℝ.
-/

open Real

namespace Magnetization.Certificate.Tangents

noncomputable section

private theorem cubic_le_arctan {x : ℝ} (hx : 0 ≤ x) : x - x^3 / 3 ≤ arctan x := by
  let f (y : ℝ) := arctan y - (y - y^3 / 3)
  have hf (y : ℝ) : HasDerivAt f (y^4 / (1 + y^2)) y := by
    have hd := (hasDerivAt_arctan y).sub
      ((hasDerivAt_id' y).sub (((hasDerivAt_id' y).pow 3).div_const 3))
    convert hd using 1
    norm_num
    field_simp
    ring
  have hm : Monotone f :=
    monotone_of_deriv_nonneg (fun y => (hf y).differentiableAt) fun y => by
      rw [(hf y).deriv]
      positivity
  have := hm hx
  simp [f] at this
  linarith

private def angleLower (x : ℝ) := if 0 ≤ x then x - x^3 / 3 else x

private theorem angleLower_le (x : ℝ) : angleLower x ≤ arctan x := by
  unfold angleLower
  split
  · exact cubic_le_arctan ‹_›
  · exact self_le_arctan (by linarith)

private def partialSum (s : ℝ) :=
  s + s^3/3 + s^5/5 + s^7/7 + s^9/9 + s^11/11

private theorem partialSum_le {s : ℝ} (hs : 0 ≤ s) (hs' : s < 1) :
    partialSum s ≤ artanh s := by
  have h := Real.sum_range_le_artanh hs hs' 6
  norm_num [Finset.sum_range_succ] at h
  exact h

/-- A purely rational sufficient condition. The choice of upper or lower
bound on the slope numerator depends on the sign of the angle estimate. -/
private theorem strict_endpoint {p b H : ℝ} (s l : ℝ)
    (hp : 0 ≤ p) (hb : 0 ≤ b) (hp' : p^2 < 1)
    (hs : 0 ≤ s) (hs' : s^2 ≤ 2*p^2 / (1+p^2))
    (hl : 0 ≤ l)
    (hl' : if 0 ≤ angleLower ((b-p)/(1+b*p)) then l^2 ≤ 2*(1+p^2)
           else 2*(1+p^2) ≤ l^2)
    (h : H < 0.99 * (2 * partialSum s +
        l / (1-p^2) * (2 * angleLower ((b-p)/(1+b*p))))) :
    H < tangent p (2 * arctan b) := by
  have hden : 0 < 1 - p^2 := by linarith
  have hsq : 0 ≤ 2*p^2 / (1+p^2) := by positivity
  have harg : s ≤ √(2*p^2 / (1+p^2)) := (le_sqrt hs hsq).2 hs'
  have hlt : √(2*p^2 / (1+p^2)) < 1 := by
    rw [sqrt_lt hsq zero_le_one, div_lt_iff₀ (by positivity)]
    linarith
  have hbase := (partialSum_le hs (harg.trans_lt hlt)).trans
    (artanh_le_artanh (by linarith) hlt harg)
  have hang : 2 * angleLower ((b-p)/(1+b*p)) ≤ 2 * arctan b - 2 * arctan p := by
    have hadd := Real.arctan_add (x := b) (y := -p) (by nlinarith)
    rw [arctan_neg, mul_neg, sub_neg_eq_add, ← sub_eq_add_neg, ← sub_eq_add_neg] at hadd
    rw [← mul_sub, hadd]
    exact mul_le_mul_of_nonneg_left (angleLower_le _) (by norm_num)
  refine h.trans_le (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left hbase (by norm_num)) ?_) (by norm_num))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hang
    (div_nonneg (sqrt_nonneg _) hden.le))
  split at hl'
  · exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right ((le_sqrt hl (by positivity)).2 hl') hden.le)
      (mul_nonneg (by norm_num) ‹_›)
  · exact mul_le_mul_of_nonpos_right
      (div_le_div_of_nonneg_right (sqrt_le_iff.2 ⟨hl, hl'⟩) hden.le)
      (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (by linarith))

/-! ## Supporting lines at the six adjacent pairs -/

/-- The line with parameter `p` majorizes the chord from height `H` at
`2 arctan b` to height `K` at `2 arctan c`. -/
def Supports (b c p H K : ℝ) : Prop :=
  p ∈ Set.Ico (0:ℝ) 1 ∧ H ≤ tangent p (2 * arctan b) ∧
    (0 < b → H < tangent p (2 * arctan b)) ∧ K < tangent p (2 * arctan c)

theorem first : Supports 0 0.20 0 0 0.5525 := by
  refine ⟨by norm_num, by norm_num [tangent], by norm_num, ?_⟩
  apply strict_endpoint 0 1.41421 <;> norm_num [angleLower, partialSum]

theorem second : Supports 0.20 0.35 0.28 0.5525 0.987 := by
  have h : 0.5525 < tangent 0.28 (2 * arctan 0.20) := by
    apply strict_endpoint 0.38131 1.46861 <;> norm_num [angleLower, partialSum]
  refine ⟨by norm_num, h.le, fun _ => h, ?_⟩
  apply strict_endpoint 0.38131 1.46860 <;> norm_num [angleLower, partialSum]

theorem third : Supports 0.35 0.50 0.42 0.987 1.457 := by
  have h : 0.987 < tangent 0.42 (2 * arctan 0.35) := by
    apply strict_endpoint 0.54762 1.53389 <;> norm_num [angleLower, partialSum]
  refine ⟨by norm_num, h.le, fun _ => h, ?_⟩
  apply strict_endpoint 0.54762 1.53388 <;> norm_num [angleLower, partialSum]

theorem fourth : Supports 0.50 0.65 0.56 1.457 1.987 := by
  have h : 1.457 < tangent 0.56 (2 * arctan 0.50) := by
    apply strict_endpoint 0.69098 1.62087 <;> norm_num [angleLower, partialSum]
  refine ⟨by norm_num, h.le, fun _ => h, ?_⟩
  apply strict_endpoint 0.69098 1.62086 <;> norm_num [angleLower, partialSum]

theorem fifth : Supports 0.65 0.80 0.68 1.987 2.610 := by
  have h : 1.987 < tangent 0.68 (2 * arctan 0.65) := by
    apply strict_endpoint 0.79522 1.71021 <;> norm_num [angleLower, partialSum]
  refine ⟨by norm_num, h.le, fun _ => h, ?_⟩
  apply strict_endpoint 0.79522 1.71020 <;> norm_num [angleLower, partialSum]

theorem sixth : Supports 0.80 1 0.80 2.610 3.310 := by
  have h : 2.610 < tangent 0.80 (2 * arctan 0.80) := by
    apply strict_endpoint 0.88345 1.81107 <;> norm_num [angleLower, partialSum]
  refine ⟨by norm_num, h.le, fun _ => h, ?_⟩
  apply strict_endpoint 0.88345 1.81107 <;> norm_num [angleLower, partialSum]

/-- Affine interpolation extends the two checked bounds to the full chord. -/
theorem Supports.interpolate {b c p H K t : ℝ} (h : Supports b c p H K)
    (ht : t ∈ Set.Icc (0:ℝ) 1) :
    (1-t)*H + t*K ≤ tangent p ((1-t)*(2*arctan b) + t*(2*arctan c)) := by
  refine (add_le_add (mul_le_mul_of_nonneg_left h.2.1 (sub_nonneg.mpr ht.2))
    (mul_le_mul_of_nonneg_left h.2.2.2.le ht.1)).trans_eq ?_
  unfold tangent
  ring

private lemma in_strip {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1) :
    2 * arctan b ∈ Set.Icc (0 : ℝ) (π/2) := by
  refine ⟨mul_nonneg (by norm_num) (arctan_nonneg.mpr hb), ?_⟩
  have h := arctan_le_arctan_iff.mpr hb'
  rw [arctan_one] at h
  linarith

private lemma segment {b c p H K v : ℝ} (h : Supports b c p H K)
    (hb : 0 ≤ b) (hbc : b < c) (hc : c ≤ 1)
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Icc 0 (π/2)) f)
    (hx : f (2*arctan b) ≤ H) (hy : f (2*arctan c) ≤ K)
    (hl : 2*arctan b ≤ v) (hr : v ≤ 2*arctan c) :
    ∃ q ∈ Set.Ico (0 : ℝ) 1, f v ≤ tangent q v := by
  have hpos : 0 < 2 * arctan c - 2 * arctan b :=
    sub_pos.mpr (mul_lt_mul_of_pos_left (arctan_strictMono hbc) (by norm_num))
  let t := (v - 2 * arctan b) / (2 * arctan c - 2 * arctan b)
  have ht : t ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr hl) hpos.le, (div_le_one hpos).mpr (by linarith)⟩
  have hv : (1-t)*(2*arctan b) + t*(2*arctan c) = v := by
    calc
      _ = 2*arctan b + t*(2*arctan c - 2*arctan b) := by ring
      _ = v := by unfold t; rw [div_mul_cancel₀ _ hpos.ne']; ring
  have hu := hf.2 (in_strip hb (hbc.le.trans hc)) (in_strip (hb.trans hbc.le) hc)
    (sub_nonneg.mpr ht.2) ht.1 (by ring)
  simp only [smul_eq_mul] at hu
  refine ⟨p, h.1, ?_⟩
  rw [← hv]
  exact hu.trans ((add_le_add (mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr ht.2))
    (mul_le_mul_of_nonneg_left hy ht.1)).trans (h.interpolate ht))

/-- Interpolation of any convex majorant satisfying the seven node bounds.
The three-lines application uses the maximum over each horizontal line. -/
theorem strip_bound {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Icc 0 (π/2)) f)
    (h0 : f 0 ≤ 0)
    (h1 : f (2 * arctan 0.20) ≤ 0.5525)
    (h2 : f (2 * arctan 0.35) ≤ 0.987)
    (h3 : f (2 * arctan 0.50) ≤ 1.457)
    (h4 : f (2 * arctan 0.65) ≤ 1.987)
    (h5 : f (2 * arctan 0.80) ≤ 2.610)
    (h6 : f (π/2) ≤ 3.310)
    {v : ℝ} (hv : v ∈ Set.Ico (0 : ℝ) (π/2)) :
    f v ≤ 0.99 * (2 * arcosh (√(1 / cos v))) := by
  suffices ∃ p ∈ Set.Ico (0 : ℝ) 1, f v ≤ tangent p v by
    obtain ⟨p, hp, h⟩ := this
    exact h.trans (tangent_le hp hv)
  rcases le_total v (2 * arctan 0.20) with h | h
  · exact segment first (by norm_num) (by norm_num) (by norm_num) hf
      (by simpa using h0) h1 (by simpa using hv.1) h
  rcases le_total v (2 * arctan 0.35) with h' | h'
  · exact segment second (by norm_num) (by norm_num) (by norm_num) hf h1 h2 h h'
  rcases le_total v (2 * arctan 0.50) with h'' | h''
  · exact segment third (by norm_num) (by norm_num) (by norm_num) hf h2 h3 h' h''
  rcases le_total v (2 * arctan 0.65) with h₄ | h₄
  · exact segment fourth (by norm_num) (by norm_num) (by norm_num) hf h3 h4 h'' h₄
  rcases le_total v (2 * arctan 0.80) with h₅ | h₅
  · exact segment fifth (by norm_num) (by norm_num) (by norm_num) hf h4 h5 h₄ h₅
  have he : 2 * arctan 1 = π / 2 := by rw [arctan_one]; ring
  exact segment sixth (by norm_num) (by norm_num) (by norm_num) hf h5
    (by rw [he]; exact h6) h₅ (by rw [he]; exact hv.2.le)

end

end Magnetization.Certificate.Tangents
