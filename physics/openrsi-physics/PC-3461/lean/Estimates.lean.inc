/-- Bound the integration constant directly from the values at 0. -/
theorem centerBound {q r t : ℝ} (hq : |q| ≤ 0.4) (hr : |r| ≤ 0.0006) (ht : |t| < 0.072) :
    |-(q*t + 3*r)/10| < 0.0031 := by
  have hqt : |q*t| ≤ 0.4 * 0.072 := by
    rw [abs_mul]
    exact mul_le_mul hq ht.le (abs_nonneg _) (by norm_num)
  rw [abs_lt]
  constructor <;> linarith [abs_le.mp hqt, abs_le.mp hr]

section Estimates
local notation "J" => Icc (-1 : ℝ) 1
local notation "J'₀" => Ioo (-1 : ℝ) 1

/-- A lower Taylor bound on either side of 0. The mean value theorem
requires derivatives only on the open interval. -/
private theorem supportEstimate {A B C : ℝ → ℝ}
    (ca : ContinuousOn A J) (cb : ContinuousOn B J)
    (da : ∀ x ∈ J'₀, HasDerivAt A (B x) x)
    (db : ∀ x ∈ J'₀, HasDerivAt B (C x) x)
    (pc : ∀ x ∈ J'₀, 0 ≤ C x) (x : ℝ) (hx : x ∈ J) :
    A 0 + B 0 * x ≤ A x ∧ (0 ≤ x → B 0 ≤ B x) ∧ (x ≤ 0 → B x ≤ B 0) := by
  have h0 : (0 : ℝ) ∈ J := by norm_num
  have hm : MonotoneOn B J := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := C) (convex_Icc _ _) cb
    · rw [interior_Icc]
      exact fun y hy => (db y hy).hasDerivWithinAt
    · rw [interior_Icc]
      exact pc
  refine ⟨?_, hm h0 hx, hm hx h0⟩
  rcases lt_trichotomy x 0 with h|h|h
  · obtain ⟨c, hc, he⟩ := exists_hasDerivAt_eq_slope A B h
      (ca.mono (Icc_subset_Icc hx.1 h0.2))
      (fun t ht => da t ⟨hx.1.trans_lt ht.1, ht.2.trans_le h0.2⟩)
    have hy : c ∈ J := ⟨hx.1.trans hc.1.le, hc.2.le.trans h0.2⟩
    have he' := (eq_div_iff (sub_ne_zero.mpr h.ne')).mp he
    linarith [mul_le_mul_of_nonpos_right (hm hy h0 hc.2.le) h.le]
  · simp [h]
  · obtain ⟨c, hc, he⟩ := exists_hasDerivAt_eq_slope A B h
      (ca.mono (Icc_subset_Icc h0.1 hx.2))
      (fun t ht => da t ⟨h0.1.trans_lt ht.1, ht.2.trans_le hx.2⟩)
    have hy : c ∈ J := ⟨h0.1.trans hc.1.le, hc.2.le.trans hx.2⟩
    have he' := (eq_div_iff (sub_ne_zero.mpr h.ne')).mp he
    linarith [mul_le_mul_of_nonneg_right (hm h0 hy hc.1.le) h.le]

private theorem twoDerivativeEstimate {A B C : ℝ → ℝ}
    (ca : ContinuousOn A J) (cb : ContinuousOn B J)
    (da : ∀ x ∈ J'₀, HasDerivAt A (B x) x)
    (db : ∀ x ∈ J'₀, HasDerivAt B (C x) x)
    (pc : ∀ x ∈ J'₀, 0 ≤ C x ∧ C x ≤ 0.000033)
    (a0 : A 0 = 0) (b0 : |B 0| < 0.00000031) (x : ℝ) (hx : x ∈ J) :
    |A x| < 0.000017 ∧ |B x| < 0.000034 := by
  have h1 := supportEstimate ca cb da db (fun y hy => (pc y hy).1) x hx
  have h2 := supportEstimate (A := fun y => 0.0000165 * y^2 - A y)
      (B := fun y => 0.000033 * y - B y) (C := fun y => 0.000033 - C y)
      ((continuousOn_const.mul (continuousOn_id.pow 2)).sub ca)
      ((continuousOn_const.mul continuousOn_id).sub cb)
      (fun y hy => ((((hasDerivAt_id' y).fun_pow 2).const_mul 0.0000165).fun_sub
        (da y hy)).congr_deriv (by norm_num; ring))
      (fun y hy => (((hasDerivAt_id' y).const_mul 0.000033).fun_sub
        (db y hy)).congr_deriv (by ring))
      (fun y hy => sub_nonneg.mpr (pc y hy).2) x hx
  have hxx : |x| ≤ 1 := abs_le.mpr hx
  have hsq : x^2 ≤ 1 := by nlinarith [hx.1, hx.2]
  have hb := abs_lt.mp b0
  have hbx : |B 0 * x| ≤ 0.00000031 * 1 := by
    rw [abs_mul]
    exact mul_le_mul b0.le hxx (abs_nonneg _) (by norm_num)
  constructor
  · rw [abs_lt]
    constructor <;> linarith [h1.1, h2.1, abs_le.mp hbx]
  · rw [abs_lt]
    rcases le_total 0 x with h|h
    · constructor <;> linarith [h1.2.1 h, h2.2.1 h, hx.2]
    · constructor <;> linarith [h1.2.2 h, h2.2.2 h, hx.1]

/-- The derivative estimates hold at the endpoints as well. A and B below
are the within-interval derivatives, so no extension beyond [−1,1] enters. -/
theorem derivativeBounds {G Q w T : ℝ → ℝ}
    (h : RestoreIntegrals G Q w T) (hs : ContDiffOn ℝ ∞ G J)
    (hg : ∀ x ∈ J, 0.21 < G x ∧ G x < 0.22)
    (hw : ∀ x ∈ J, 0.5 ≤ w x ∧ w x ≤ 1.5)
    (hq : |Q 0| ≤ 0.4) (hr : |deriv Q 0| ≤ 0.0006) (ht : |T 0| < 0.072)
    (x : ℝ) (hx : x ∈ J) :
    |derivWithin G J x| < 0.000017 ∧ |derivWithin (derivWithin G J) J x| < 0.000034 := by
  let A := derivWithin G J
  let B := derivWithin A J
  have h0 : (0 : ℝ) ∈ J'₀ := by norm_num
  have hi := restore_of_integrals G Q w T h
  have hu : UniqueDiffOn ℝ J := uniqueDiffOn_Icc (by norm_num)
  have hA : ContDiffOn ℝ ∞ A J := ((contDiffOn_infty_iff_derivWithin hu).mp hs).2
  have hB : ContDiffOn ℝ ∞ B J := ((contDiffOn_infty_iff_derivWithin hu).mp hA).2
  have da (y : ℝ) (hy : y ∈ J'₀) : HasDerivAt A (B y) y :=
    (hA.differentiableOn (by simp) y (Ioo_subset_Icc_self hy)).hasDerivWithinAt.hasDerivAt
      (Icc_mem_nhds hy.1 hy.2)
  have eb (y : ℝ) (hy : y ∈ J'₀) : B y = iteratedDeriv 2 G y := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, ← (da y hy).deriv]
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [isOpen_Ioo.mem_nhds hy] with z hz
    exact derivWithin_of_mem_nhds (Icc_mem_nhds hz.1 hz.2)
  refine twoDerivativeEstimate (C := fun y => G y * w y / 10000)
    hA.continuousOn hB.continuousOn da ?_ ?_ ?_ ?_ x hx
  · intro y hy
    apply (hi.gThird y hy).congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds hy] with z hz
    exact eb z hz
  · intro y hy
    have hc := Ioo_subset_Icc_self hy
    have pg : 0 ≤ G y := (hi.posG y hy).le
    have pw : 0 ≤ w y := by linarith [(hw y hc).1]
    refine ⟨div_nonneg (mul_nonneg pg pw) (by norm_num), ?_⟩
    linarith [mul_le_mul (hg y hc).2.le (hw y hc).2 pw (by norm_num)]
  · exact (derivWithin_of_mem_nhds (Icc_mem_nhds h0.1 h0.2)).trans (restore_first_zero G Q w T h)
  · rw [eb 0 h0, hi.center, restore_t_zero G Q w T h, abs_lt]
    constructor <;> linarith [abs_lt.mp (centerBound hq hr ht)]

end Estimates

#print axioms derivativeBounds
