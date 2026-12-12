import AdSUniqueField

/- A C¹ profile on a half interval is compared with any other such
profile having the same first-axis data. No information is needed
at a second axis, and the two interval lengths can differ. -/
open Set Filter Topology
set_option autoImplicit false
noncomputable section
namespace PC3461.AdSOrbit

structure RightGerm (g p κ K b : ℝ) (G P Q : ℝ → ℝ) : Prop where
  length : 0 < b
  cg : ContDiffOn ℝ 1 G (Icc 0 b)
  cp : ContDiffOn ℝ 1 P (Icc 0 b)
  cq : ContDiffOn ℝ 1 Q (Icc 0 b)
  g0 : G 0 = g
  p0 : P 0 = p
  q0 : Q 0 = 0
  slope : derivWithin Q (Icc 0 b) 0 = κ
  pg : ∀ x ∈ Icc 0 b, 0 < G x
  pp : ∀ x ∈ Icc 0 b, 0 < P x
  pq : ∀ x ∈ Ioo 0 b, 0 < Q x
  acc : ∀ x ∈ Ioo 0 b, HasDerivAt (deriv Q) (-2+6*G x) x
  u : ∀ x ∈ Ioo 0 b, HasDerivAt (fun y => Q y * (deriv G y / G y))
    (P x / G x - 2 + 2*G x) x
  v : ∀ x ∈ Ioo 0 b, HasDerivAt (fun y => Q y * (deriv P y / P y))
    (K / (G x * P x^2) - P x / G x + 2*G x) x

variable {g p κ K b d : ℝ} {G P Q G' P' Q' : ℝ → ℝ}

private abbrev State := ℝ × ℝ × ℝ
private def S (K : ℝ) (a : State) : State :=
  (a.2.2, a.2.1/a.1 - 2 + 2*a.1, K/(a.1*a.2.1^2) - a.2.1/a.1 + 2*a.1)

private def F (a : State × State) : State :=
  (a.1.1 * a.2.2.1 / a.2.1, a.1.2.1 * a.2.2.2 / a.2.1, -2 + 6 * a.1.1)

private def U (b : ℝ) (G P Q : ℝ → ℝ) (x : ℝ) : State :=
  (G x,P x,derivWithin Q (Icc 0 b) x)

private def W (b : ℝ) (G P Q : ℝ → ℝ) (x : ℝ) : State :=
  (Q x, Q x * (derivWithin G (Icc 0 b) x / G x), Q x * (derivWithin P (Icc 0 b) x / P x))

private theorem RightGerm.flow (h : RightGerm g p κ K b G P Q) :
    AdSUniqueField.Flow F (S K) (g,p,κ) (U b G P Q) (W b G P Q) := by
  have ud := uniqueDiffOn_Icc h.length
  have dc := h.cq.continuousOn_derivWithin ud le_rfl
  have dg := h.cg.continuousOn_derivWithin ud le_rfl
  have dp := h.cp.continuousOn_derivWithin ud le_rfl
  have start : (0:ℝ) ∈ Icc 0 b := left_mem_Icc.mpr h.length.le
  have near : ∀ᶠ x in 𝓝[>] (0:ℝ), x ∈ Ioo 0 b := Ioo_mem_nhdsGT h.length
  have eq (A : ℝ → ℝ) {x : ℝ} (hx : x ∈ Ioo 0 b) :
      derivWithin A (Icc 0 b) =ᶠ[𝓝 x] deriv A := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    exact derivWithin_of_mem_nhds (Icc_mem_nhds hy.1 hy.2)
  refine ⟨by simp [U,h.g0,h.p0,h.slope],by simp [W,h.q0],?_,?_,?_,?_⟩
  · exact ((h.cg.continuousOn 0 start).prodMk
      ((h.cp.continuousOn 0 start).prodMk (dc 0 start))).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGT h.length)
  · have cq := h.cq.continuousOn 0 start
    have cu := cq.mul ((dg 0 start).div (h.cg.continuousOn 0 start) (h.pg 0 start).ne')
    have cv := cq.mul ((dp 0 start).div (h.cp.continuousOn 0 start) (h.pp 0 start).ne')
    exact (cq.prodMk (cu.prodMk cv)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGT h.length)
  · filter_upwards [near] with x hx
    have nx := Icc_mem_nhds hx.1 hx.2
    have dG := ((h.cg.differentiableOn one_ne_zero).differentiableAt nx).hasDerivAt
    have dP := ((h.cp.differentiableOn one_ne_zero).differentiableAt nx).hasDerivAt
    have dR := (h.acc x hx).congr_of_eventuallyEq (eq Q hx)
    refine (dG.prodMk (dP.prodMk dR)).congr_deriv ?_
    have xn := hx.1.ne'
    have g0 := (h.pg x (Ioo_subset_Icc_self hx)).ne'
    have p0 := (h.pp x (Ioo_subset_Icc_self hx)).ne'
    have q0 := (h.pq x hx).ne'
    simp only [F, U, W, Prod.smul_mk, smul_eq_mul, derivWithin_of_mem_nhds nx, Prod.mk.injEq]
    exact ⟨by field_simp,by field_simp,trivial⟩
  · filter_upwards [near] with x hx
    have nx := Icc_mem_nhds hx.1 hx.2
    have dQ := ((h.cq.differentiableOn one_ne_zero).differentiableAt nx).hasDerivAt
    apply HasDerivAt.congr_of_eventuallyEq (f := fun y => (Q y,Q y*(deriv G y/G y),Q y*(deriv P y/P y)))
    · simpa only [S, U, derivWithin_of_mem_nhds nx] using
        dQ.prodMk ((h.u x hx).prodMk (h.v x hx))
    · filter_upwards [eq G hx,eq P hx] with y e₁ e₂
      simp only [W,e₁,e₂]

/-- Uniqueness among C¹ data up to the left axis. Only the three indicated
second-order equations in the open interval are needed. -/
theorem RightGerm.unique (hk : 0 < κ) (h : RightGerm g p κ K b G P Q)
    (h' : RightGerm g p κ K d G' P' Q') :
    G =ᶠ[𝓝[>] 0] G' ∧ P =ᶠ[𝓝[>] 0] P' ∧ Q =ᶠ[𝓝[>] 0] Q' := by
  have start := left_mem_Icc.mpr h.length.le
  have hg := h.g0 ▸ h.pg 0 start
  have hp := h.p0 ▸ h.pp 0 start
  have f : ContDiffAt ℝ 1 F ((g,p,κ),S K (g,p,κ)) := by
    unfold F
    fun_prop (disch := simpa [S] using hk.ne')
  have s : ContDiffAt ℝ 1 (S K) (g,p,κ) := by
    unfold S
    fun_prop (disch := dsimp; positivity)
  obtain ⟨u,w⟩ := AdSUniqueField.unique h.flow h'.flow f s
  exact ⟨u.mono (fun _ e => congrArg Prod.fst e),
    u.mono (fun _ e => congrArg (fun z : State => z.2.1) e),
    w.mono (fun _ e => congrArg Prod.fst e)⟩

theorem Germ.right (h : Germ g p κ K G P Q) : ∃ b, RightGerm g p κ K b G P Q := by
  have full := h.ag.eventually_analyticAt.and
    (h.ap.eventually_analyticAt.and (h.aq.eventually_analyticAt.and
      (h.pg.and (h.pp.and (h.acc.and (h.u.and h.v))))))
  obtain ⟨b,hb,hb'⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp
    (full.filter_mono (nhdsWithin_le_nhds (s := Ici 0)))
  obtain ⟨t,ht,ht'⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp h.pq
  change 0 < t at ht
  have sub := Icc_subset_Icc (le_refl (0:ℝ)) (min_le_left b t)
  have pos := lt_min hb ht
  refine ⟨min b t,pos,?_,?_,?_,h.g0,h.p0,h.q0,?_,?_,?_,?_,?_,?_,?_⟩
  · exact fun _ hx => (hb' (sub hx)).1.contDiffAt.contDiffWithinAt
  · exact fun _ hx => (hb' (sub hx)).2.1.contDiffAt.contDiffWithinAt
  · exact fun _ hx => (hb' (sub hx)).2.2.1.contDiffAt.contDiffWithinAt
  · rw [← h.slope]
    exact h.aq.differentiableAt.hasDerivAt.hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc pos 0 (left_mem_Icc.mpr pos.le))
  · exact fun _ hx => (hb' (sub hx)).2.2.2.1
  · exact fun _ hx => (hb' (sub hx)).2.2.2.2.1
  · exact fun _ hx => ht' ⟨hx.1,hx.2.le.trans (min_le_right _ _)⟩
  · exact fun _ hx => (hb' (sub (Ioo_subset_Icc_self hx))).2.2.2.2.2.1
  · exact fun _ hx => (hb' (sub (Ioo_subset_Icc_self hx))).2.2.2.2.2.2.1
  · exact fun _ hx => (hb' (sub (Ioo_subset_Icc_self hx))).2.2.2.2.2.2.2

private theorem extend (h : AnalyticAt ℝ G 0) (h' : AnalyticAt ℝ G' 0)
    (e : G =ᶠ[𝓝[>] 0] G') : G =ᶠ[𝓝 0] G' := by
  rcases h.eventually_eq_or_eventually_ne h' with he|hn
  · exact he
  · obtain ⟨x,hx,nx⟩ := (e.and (hn.filter_mono (nhdsGT_le_nhdsNE 0))).exists
    exact (nx hx).elim

/-- The one-sided uniqueness result fixes the whole analytic germ,
including its continuation to negative volume coordinate. -/
theorem Germ.unique (hk : 0 < κ) (h : Germ g p κ K G P Q) (h' : Germ g p κ K G' P' Q') :
    G =ᶠ[𝓝 0] G' ∧ P =ᶠ[𝓝 0] P' ∧ Q =ᶠ[𝓝 0] Q' := by
  obtain ⟨_,right⟩ := h.right
  obtain ⟨_,right'⟩ := h'.right
  obtain ⟨eG,eP,eQ⟩ := RightGerm.unique hk right right'
  exact ⟨extend h.ag h'.ag eG, extend h.ap h'.ap eP, extend h.aq h'.aq eQ⟩

#print axioms RightGerm.unique
#print axioms Germ.right
#print axioms Germ.unique
end PC3461.AdSOrbit
end
