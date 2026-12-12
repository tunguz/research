/- Consistency check for the positive sign. This starts with the scalar
   equation for G, so it does not assume or assert a derivation of that
   equation from arbitrary OrbitData. -/
section Positive
variable {a b Λ : ℝ} {G Q : ℝ → ℝ}

/-- Affinity on the closed interval follows from the interior second
derivative equation, provided G is continuous up to both ends. -/
private theorem affine_of_zero_second (hab : a < b) (hc : ContinuousOn G (Icc a b))
    (h1 : ∀ x ∈ Ioo a b, DifferentiableAt ℝ G x)
    (h2 : ∀ x ∈ Ioo a b, HasDerivAt (deriv G) 0 x) :
    ∃ u v : ℝ, EqOn G (fun x => u + v * x) (Icc a b) := by
  obtain ⟨z, hz⟩ := exists_between hab
  let v := deriv G z
  have hv (x : ℝ) (hx : x ∈ Ioo a b) : HasDerivAt G v x := by
    have hd : DifferentiableOn ℝ (deriv G) (Ioo a b) :=
      fun t ht => (h2 t ht).differentiableAt.differentiableWithinAt
    have he : EqOn (deriv (deriv G)) 0 (Ioo a b) := fun t ht => (h2 t ht).deriv
    exact (h1 x hx).hasDerivAt.congr_deriv
      (isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo hd he hx hz)
  refine ⟨G a - v*a, v, ?_⟩
  intro x hx
  change G x = G a - v*a + v*x
  rcases hx.1.eq_or_lt with h|h
  · rw [← h]; ring
  obtain ⟨c, _, he⟩ := exists_hasDerivAt_eq_slope G (fun _ => v) h
    (hc.mono (Icc_subset_Icc le_rfl hx.2))
    (fun t ht => hv t ⟨ht.1, ht.2.trans_le hx.2⟩)
  linarith [(eq_div_iff (sub_ne_zero.mpr h.ne')).mp he]

/-- For Λ > 0 the first scalar equation alone implies affinity. The
quantity Q³ G‴ G″ / G is nondecreasing and vanishes at both endpoints.
We use within-interval derivatives in that quantity to ensure continuity. -/
theorem reduced_affine_of_positive (hab : a < b) (hl : 0 < Λ)
    (hg : ContDiffOn ℝ ∞ G (Icc a b)) (hq : ContinuousOn Q (Icc a b))
    (pg : ∀ x ∈ Icc a b, 0 < G x) (pq : ∀ x ∈ Ioo a b, 0 < Q x)
    (qa : Q a = 0) (qb : Q b = 0)
    (ode : ∀ x ∈ Ioo a b, HasDerivAt (fun y => Q y^3 * iteratedDeriv 3 G y / G y)
      (10 * Λ * Q x^2 * iteratedDeriv 2 G x) x) :
    ∃ u v : ℝ, EqOn G (fun x => u + v * x) (Icc a b) := by
  let I := Icc a b
  let A := derivWithin G I
  let B := derivWithin A I
  let C := derivWithin B I
  let F := fun x => Q x^3 * C x / G x * B x
  let H := fun x => 10 * Λ * Q x^2 * B x^2 + Q x^3 * C x^2 / G x
  have hu := uniqueDiffOn_Icc hab
  have ha : ContDiffOn ℝ ∞ A I := ((contDiffOn_infty_iff_derivWithin hu).mp hg).2
  have hb : ContDiffOn ℝ ∞ B I := ((contDiffOn_infty_iff_derivWithin hu).mp ha).2
  have hc : ContDiffOn ℝ ∞ C I := ((contDiffOn_infty_iff_derivWithin hu).mp hb).2
  have hf : ContinuousOn F I := (((hq.pow 3).mul hc.continuousOn).div hg.continuousOn
    (fun x hx => (pg x hx).ne')).mul hb.continuousOn
  have diff {f : ℝ → ℝ} (h : ContDiffOn ℝ ∞ f I) (x : ℝ) (hx : x ∈ Ioo a b) :
      HasDerivAt f (derivWithin f I x) x :=
    (h.differentiableOn (by simp) x (Ioo_subset_Icc_self hx)).hasDerivWithinAt.hasDerivAt
      (Icc_mem_nhds hx.1 hx.2)
  have eb (x : ℝ) (hx : x ∈ Ioo a b) : B x = iteratedDeriv 2 G x := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    refine (diff ha x hx).deriv.symm.trans ?_
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
    exact (diff hg t ht).deriv.symm
  have ec (x : ℝ) (hx : x ∈ Ioo a b) : C x = iteratedDeriv 3 G x := by
    rw [iteratedDeriv_succ]
    refine (diff hb x hx).deriv.symm.trans ?_
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
    exact eb t ht
  have df (x : ℝ) (hx : x ∈ Ioo a b) : HasDerivAt F (H x) x := by
    have hd : HasDerivAt (fun y => Q y ^ 3 * C y / G y) (10*Λ*Q x^2*B x) x := by
      rw [eb x hx]
      apply (ode x hx).congr_of_eventuallyEq
      filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
      rw [ec y hy]
    refine (hd.fun_mul (diff hb x hx)).congr_deriv ?_
    change 10*Λ*Q x^2*B x * B x + Q x^3*C x/G x * C x = H x
    unfold H
    ring
  have hm : MonotoneOn F I := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := H) (convex_Icc _ _) hf
    · rw [interior_Icc]
      exact fun x hx => (df x hx).hasDerivWithinAt
    · rw [interior_Icc]
      intro x hx
      have hq0 := pq x hx
      have hg0 := pg x (Ioo_subset_Icc_self hx)
      unfold H
      positivity
  have fzero (x : ℝ) (hx : x ∈ I) : F x = 0 := by
    have ea : F a = 0 := by simp [F, qa]
    have eq : F b = 0 := by simp [F, qb]
    exact le_antisymm ((hm hx (right_mem_Icc.mpr hab.le) hx.2).trans_eq eq)
      (ea.symm.trans_le (hm (left_mem_Icc.mpr hab.le) hx hx.1))
  refine affine_of_zero_second hab hg.continuousOn
    (fun x hx => (diff hg x hx).differentiableAt) ?_
  intro x hx
  have he : H x = 0 := by
    have hd : HasDerivAt F 0 x := by
      apply (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
      filter_upwards [Icc_mem_nhds hx.1 hx.2] with t ht
      exact fzero t ht
    exact (df x hx).unique hd
  have hq0 := pq x hx
  have hg0 := pg x (Ioo_subset_Icc_self hx)
  have bzero : B x = 0 := by
    by_contra hn
    have hp : 0 < H x := by unfold H; positivity
    exact hp.ne' he
  rw [← bzero]
  apply (diff ha x hx).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
  exact (diff hg t ht).deriv

#print axioms reduced_affine_of_positive

end Positive
