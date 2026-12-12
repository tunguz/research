/- Two convex barriers for the Dirichlet solution. Their secant inequalities
control the derivative even at the endpoints, where we use derivWithin. -/

private def barrier (Q : ℝ → ℝ) (s x : ℝ) : ℝ :=
  s * Q x - (s * 5/14 + 0.0003) * (1 - x^2)

private theorem barrier_diff {Q : ℝ → ℝ} {x d : ℝ} {I : Set ℝ}
    (h : HasDerivWithinAt Q d I x) (s : ℝ) :
    HasDerivWithinAt (barrier Q s) (s*d + 2*(s*5/14 + 0.0003)*x) I x := by
  refine ((h.const_mul s).sub ((((hasDerivAt_id' x).pow 2).const_sub 1).const_mul
    (s*5/14 + 0.0003)).hasDerivWithinAt).congr_deriv ?_
  norm_num
  ring

private theorem convex_barrier {G Q w : ℝ → ℝ} (h : RestoreInput G Q w)
    (cq : ContDiffOn ℝ ∞ Q (Icc (-1) 1))
    (g : ∀ x ∈ Icc (-1) 1, |G x - 3/14| ≤ 0.0001)
    (s : ℝ) (hs : s = 1 ∨ s = -1) : ConvexOn ℝ (Icc (-1) 1) (barrier Q s) := by
  apply convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc _ _)
    (f' := fun x => s*deriv Q x + 2*(s*5/14 + 0.0003)*x)
    (f'' := fun x => s*(-2 + 6*G x) + 2*(s*5/14 + 0.0003))
  · have hq := cq.continuousOn
    unfold barrier
    fun_prop
  · rw [interior_Icc]
    exact fun x hx => barrier_diff (h.diffQ x hx).hasDerivAt.hasDerivWithinAt s
  · rw [interior_Icc]
    intro x hx
    refine (((h.qSecond x hx).const_mul s).add
      ((hasDerivAt_id' x).const_mul (2*(s*5/14+0.0003)))).hasDerivWithinAt.congr_deriv ?_
    ring
  · rw [interior_Icc]
    intro x hx
    have hg := abs_le.mp (g x (Ioo_subset_Icc_self hx))
    rcases hs with rfl | rfl <;> linarith

theorem dirichlet_bounds {G Q w : ℝ → ℝ} (h : RestoreInput G Q w)
    (cq : ContDiffOn ℝ ∞ Q (Icc (-1) 1)) (left : Q (-1) = 0) (right : Q 1 = 0)
    (g : ∀ x ∈ Icc (-1) 1, |G x - 3/14| ≤ 0.0001) (x : ℝ) (hx : x ∈ Icc (-1) 1) :
    |Q x - 5/14 * (1-x^2)| ≤ 0.0003 * (1-x^2) ∧
    |derivWithin Q (Icc (-1) 1) x + 5/7*x| ≤ 0.0006 := by
  have hl : (-1 : ℝ) ∈ Icc (-1) 1 := by norm_num
  have hr : (1 : ℝ) ∈ Icc (-1) 1 := by norm_num
  have z₁ (s : ℝ) : barrier Q s (-1) = 0 := by simp [barrier, left]
  have z₂ (s : ℝ) : barrier Q s 1 = 0 := by simp [barrier, right]
  have le (s : ℝ) (hs : s = 1 ∨ s = -1) : barrier Q s x ≤ 0 := by
    have hc := (convex_barrier h cq g s hs).2 hl hr
      (show 0 ≤ (1-x)/2 by linarith [hx.2]) (show 0 ≤ (1+x)/2 by linarith [hx.1])
      (by ring)
    rw [smul_eq_mul, smul_eq_mul, show (1-x)/2*(-1)+(1+x)/2*1 = x by ring,
      z₁, z₂, smul_zero, smul_zero, add_zero] at hc
    exact hc
  have hd := (cq.differentiableOn (by simp) x hx).hasDerivWithinAt
  have de (s : ℝ) (hs : s = 1 ∨ s = -1) :
      s * (derivWithin Q (Icc (-1) 1) x + 5/7*x) ≤ 0.0006 := by
    have hn : -s = 1 ∨ -s = -1 := by rcases hs with rfl | rfl <;> norm_num
    rcases hx.2.lt_or_eq with hlt | heq
    · have hslope := (convex_barrier h cq g s hs).le_slope_of_hasDerivWithinAt hx hr hlt
        (barrier_diff hd s)
      rw [slope_def_field, z₂, le_div_iff₀ (sub_pos.mpr hlt)] at hslope
      have hneg := le (-s) hn
      apply le_of_mul_le_mul_right _ (sub_pos.mpr hlt)
      unfold barrier at hslope hneg
      linarith
    · subst x
      have hslope := (convex_barrier h cq g (-s) hn).slope_le_of_hasDerivWithinAt hl hr
        (by norm_num) (barrier_diff hd (-s))
      rw [slope_def_field, z₁, z₂, sub_zero, zero_div] at hslope
      linarith
  constructor
  · have lp := le 1 (Or.inl rfl)
    have lm := le (-1) (Or.inr rfl)
    unfold barrier at lp lm
    rw [abs_le]
    constructor <;> linarith
  · rw [abs_le]
    constructor <;> linarith [de 1 (Or.inl rfl), de (-1) (Or.inr rfl)]

#print axioms dirichlet_bounds
