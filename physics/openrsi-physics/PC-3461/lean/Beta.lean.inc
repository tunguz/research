namespace FP

local notation "I" => Icc (-1 : ℝ) 1

private lemma beta_sq {x : ℝ} (hx : |x| ≤ 1) : |x^2| ≤ 1 := by
  simpa [pow_two] using absProd hx hx

/-- On the segment from zero to x the integration length and the absolute
value of the polynomial kernel are both at most one. -/
private lemma beta_moment {f : ℝ → ℝ} {C : ℝ} (h : ∀ y ∈ I, |f y| ≤ C)
    (x : ℝ) (hx : x ∈ I) :
    |∫ y in (0:ℝ)..x, (x-y)^2 * f y| ≤ C := by
  have hlen : |x - 0| ≤ 1 := by rw [sub_zero]; exact abs_le.mpr hx
  have hc := (abs_nonneg _).trans (h x hx)
  rw [← Real.norm_eq_abs]
  refine le_trans (b := C * |x - 0|) ?_ (by simpa using mul_le_mul_of_nonneg_left hlen hc)
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro y hy
  have hy' := uIoc_subset_uIcc hy
  have hxy := (abs_sub_right_of_mem_uIcc hy').trans hlen
  have hi : y ∈ I := uIcc_subset_Icc (show (0 : ℝ) ∈ I by norm_num) hx hy'
  rw [Real.norm_eq_abs]
  simpa using absProd (beta_sq hxy) (h y hi)

theorem beta_bound {G Q w T : ℝ → ℝ}
    (hg : ∀ x ∈ I, |G x| ≤ 0.22) (hw : ∀ x ∈ I, |w x| ≤ 1.5)
    (hq : |Q 0| ≤ 0.36) (hr : |deriv Q 0| ≤ 0.0006) (ht : |T 0| ≤ 0.35)
    (x : ℝ) (hx : x ∈ I) : |restoreBeta G Q w T x| ≤ 0.173 := by
  have hc : |-(Q 0 * T 0 + 3 * deriv Q 0) / 10| ≤ 0.013 := by
    rw [abs_le]
    constructor <;> linarith [abs_le.mp (absProd hq ht), abs_le.mp hr]
  have hm := beta_moment (f := fun y => G y*w y)
    (fun y hy => absProd (hg y hy) (hw y hy)) x hx
  have ht₁ := absProd hc (beta_sq (abs_le.mpr hx))
  unfold restoreBeta
  rw [abs_le]
  constructor <;> linarith [abs_le.mp ht₁, abs_le.mp hm]

theorem beta_diff {G Q w T G' Q' w' T' : ℝ → ℝ} {d : ℝ}
    (cg : ContinuousOn G I) (cw : ContinuousOn w I)
    (cg' : ContinuousOn G' I) (cw' : ContinuousOn w' I)
    (hg : ∀ x ∈ I, |G x| ≤ 0.22) (hw' : ∀ x ∈ I, |w' x| ≤ 1.5)
    (hq : |Q 0| ≤ 0.36) (ht' : |T' 0| ≤ 0.35)
    (hd : 0 ≤ d) (dg : ∀ x ∈ I, |G x - G' x| ≤ d/10000)
    (dw : ∀ x ∈ I, |w x - w' x| ≤ d) (dq : |Q 0 - Q' 0| ≤ 0.0003*d)
    (dr : |deriv Q 0 - deriv Q' 0| ≤ 0.0006*d) (dt : |T 0 - T' 0| ≤ 0.6*d)
    (x : ℝ) (hx : x ∈ I) :
    |restoreBeta G Q w T x - restoreBeta G' Q' w' T' x| ≤ 0.124*d := by
  have hc : |-(Q 0 * T 0 + 3 * deriv Q 0) / 10 -
      -(Q' 0 * T' 0 + 3 * deriv Q' 0) / 10| ≤ 0.022*d := by
    rw [abs_le]
    constructor <;> linarith [abs_le.mp (diffProd hq ht' dq dt), abs_le.mp dr]
  have ht₁ := absProd hc (beta_sq (abs_le.mpr hx))
  rw [sub_mul] at ht₁
  have hm := beta_moment (f := fun y => G y*w y - G' y*w' y)
    (fun y hy => diffProd (hg y hy) (hw' y hy) (dg y hy) (dw y hy)) x hx
  have hi := uIcc_subset_Icc (show (0:ℝ) ∈ I by norm_num) hx
  have hker : ContinuousOn (fun y => (x-y)^2) (uIcc 0 x) := by fun_prop
  simp_rw [mul_sub] at hm
  rw [intervalIntegral.integral_sub (f := fun y => (x-y)^2 * (G y*w y))
    (g := fun y => (x-y)^2 * (G' y*w' y)) (hker.mul ((cg.mul cw).mono hi)).intervalIntegrable
    (hker.mul ((cg'.mul cw').mono hi)).intervalIntegrable] at hm
  unfold restoreBeta
  rw [abs_le]
  constructor <;> linarith [abs_le.mp ht₁, abs_le.mp hm]

#print axioms beta_bound
#print axioms beta_diff
end FP
