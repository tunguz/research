import BifurcationRelative

/- Strict sign from the squared mode. The variation of the alternating
product starts at zero and cannot decrease, and cannot vanish at a
point where its derivative is positive. -/
open Set Metric Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 250000
noncomputable section
namespace PC3461.Bifurcation
open AdSResponse AdSSection Match Negative
attribute [local fun_prop] analyticAt_fst analyticAt_snd AnalyticAt.prod

variable {b t κ x : ℝ} {f : ℝ → ℝ → ℝ}

theorem mixed (h : AnalyticAt ℝ (fun z : ℝ × ℝ => f z.1 z.2) (b,x)) :
    HasDerivAt (partial₁ f b) (deriv (fun c => deriv (f c) x) b) x := by
  let F := fun z : ℝ × ℝ => f z.1 z.2
  have a : AnalyticAt ℝ F (b,x) := h
  have d := a.fderiv.differentiableAt.hasFDerivAt
  have e := d.comp_hasDerivAt (f:=fun y => (b,y)) x
    ((hasDerivAt_const _ _).prodMk (hasDerivAt_id' _))
  have g := d.comp_hasDerivAt (f:=fun c => (c,x)) b
    ((hasDerivAt_id' _).prodMk (hasDerivAt_const _ _))
  have u : HasDerivAt (fun y => fderiv ℝ F (b,y) (1,0))
      (fderiv ℝ (fderiv ℝ F) (b,x) (0,1) (1,0)) x := by
    simpa only [map_zero,add_zero] using! e.clm_apply (hasDerivAt_const x (1,0))
  have v : HasDerivAt (fun c => fderiv ℝ F (c,x) (0,1))
      (fderiv ℝ (fderiv ℝ F) (b,x) (1,0) (0,1)) b := by
    simpa only [map_zero,add_zero] using! g.clm_apply (hasDerivAt_const b (0,1))
  have r : HasDerivAt (fun c => deriv (f c) x)
      (fderiv ℝ (fderiv ℝ F) (b,x) (1,0) (0,1)) b := by
    apply v.congr_of_eventuallyEq
    have o : Tendsto (fun c => (c,x)) (𝓝 b) (𝓝 (b,x)) := tendsto_id.prodMk_nhds tendsto_const_nhds
    filter_upwards [o.eventually a.eventually_analyticAt] with c l
    exact (l.differentiableAt.hasFDerivAt.comp_hasDerivAt (f:=fun y => (c,y)) x
      ((hasDerivAt_const _ _).prodMk (hasDerivAt_id' _))).deriv
  have w : ContDiffAt ℝ 2 F (b,x) := a.contDiffAt
  rw [r.deriv,w.isSymmSndFDerivAt (by norm_num) (1,0) (0,1)]
  apply u.congr_of_eventuallyEq
  have o : Tendsto (fun y => (b,y)) (𝓝 x) (𝓝 (b,x)) := tendsto_const_nhds.prodMk_nhds tendsto_id
  filter_upwards [o.eventually a.eventually_analyticAt] with y l
  exact (l.differentiableAt.hasFDerivAt.comp_hasDerivAt (f:=fun c => (c,y)) b
    ((hasDerivAt_id' _).prodMk (hasDerivAt_const _ _))).deriv

theorem Region.line (h : Region b t) : ∀ᶠ c in 𝓝 b, Region c t :=
  (show Tendsto (fun c => (c,t)) (𝓝 b) (𝓝 (b,t)) from
    tendsto_id.prodMk_nhds tendsto_const_nhds).eventually h.near

theorem current_start (b t κ : ℝ) : current b t κ (-1)=0 := by
  simp [current,shape]

theorem compare_start (b t κ : ℝ) : partial₁ (compare b t κ) b (-1)=0 := by
  simp [partial₁,compare,cross,current_start]

theorem compare_d (h : Region b t) (p : 0<κ) (i : x ∈ Global.J) :
    HasDerivAt (partial₁ (compare b t κ) b)
      (10/(3*b*b)*shape t x^3*wave b t κ x ^ 2) x := by
  have j : x ∈ Ico (-1:ℝ) 1 := ⟨i.1.le,i.2⟩
  refine (mixed ((h.compare_ext p j).actual i.1)).congr_deriv ?_
  have r : AnalyticAt ℝ (fun c => 10/(3*c*b)*shape t x^3*wave b t κ x*wave c t κ x) b := by
    have a : AnalyticAt ℝ (fun c => wave c t κ x) b := (h.wave_ext p j).joint j.1
    fun_prop (disch := norm_num [h.pos.ne'])
  have e := ((hasDerivAt_id' b).sub_const b).fun_mul r.differentiableAt.hasDerivAt
  have l : (fun c => deriv (compare b t κ c) x) =ᶠ[𝓝 b]
      (fun c => (c-b)*(10/(3*c*b)*shape t x^3*wave b t κ x*wave c t κ x)) := by
    filter_upwards [h.line] with c k
    exact (compare_rate h k p i).deriv
  rw [(e.congr_of_eventuallyEq l).deriv]
  ring

theorem compare_positive (h : Region b t) (p : 0<κ) (i : x ∈ Global.J)
    (v : wave b t κ x≠0) : 0<partial₁ (compare b t κ) b x := by
  let H := partial₁ (compare b t κ) b
  have c : ContinuousOn H (Ico (-1) 1) :=
    fun _ j => ((h.compare_ext p j).partial₁.trace j.1).mono Ico_subset_Ici_self
  have m : MonotoneOn H (Ico (-1) 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ico _ _) c <;> rw [interior_Ico]
    · exact fun _ j => (compare_d h p j).differentiableAt.differentiableWithinAt
    intro y j
    unfold H
    rw [(compare_d h p j).deriv]
    exact mul_nonneg (mul_pos (div_pos (by norm_num) (mul_pos (mul_pos (by norm_num)
      h.pos) h.pos)) (pow_pos (h.shape_pos j) _)).le (sq_nonneg _)
  have w (y : ℝ) (j : y ∈ Global.J) : 0≤H y :=
    (compare_start b t κ).symm.le.trans (m (by norm_num) ⟨j.1.le,j.2⟩ j.1.le)
  refine (w x i).lt_of_ne ?_
  intro e
  have l : IsLocalMin H x := by
    filter_upwards [isOpen_Ioo.eventually_mem i] with y j
    exact e.symm.le.trans (w y j)
  have d := l.hasDerivAt_eq_zero (compare_d h p i)
  exact (mul_pos (mul_pos (div_pos (by norm_num) (mul_pos (mul_pos (by norm_num)
    h.pos) h.pos)) (pow_pos (h.shape_pos i) _)) (sq_pos_of_ne_zero v)).ne' d

#print axioms compare_d
#print axioms compare_positive
end PC3461.Bifurcation
end
