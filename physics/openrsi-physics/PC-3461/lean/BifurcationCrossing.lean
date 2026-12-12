import BifurcationMonotone

/- The determinant of regular waves crosses zero at every resonance.
Move the comparison section, if necessary, to avoid any nodal point. -/
open Set Metric Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 250000
noncomputable section
namespace PC3461.Bifurcation
open AdSResponse AdSSection Match Negative
attribute [local fun_prop] analyticAt_fst analyticAt_snd AnalyticAt.prod

variable {b t κ x : ℝ}

theorem Region.wave_some (h : Region b t) (p : 0<κ) :
    ∃ x ∈ Global.J, wave b t κ x≠0 := by
  by_contra! l
  have e : EqOn (wave b t κ) (fun _ => 0) Global.J := fun x i => l x i
  have r := e.of_subset_closure (h.half_wave p) continuousOn_const Ioo_subset_Ico_self
    (by unfold Global.J; rw [closure_Ioo (by norm_num : (-1:ℝ)≠1)]; exact Ico_subset_Icc_self)
  exact wave_start h p (r (by norm_num))

theorem Region.section (h : Region b t) :
    ∃ x ∈ Global.J, wave b t 1 x≠0 ∧ wave b (-t) (otherSlope t) (-x)≠0 := by
  obtain ⟨x,i,v⟩ := h.wave_some zero_lt_one
  obtain ⟨y,j,w⟩ := h.symmetric.wave_some h.slope
  by_contra! l
  have e : wave b t 1 =ᶠ[𝓝 (-y)] fun _ => 0 := by
    have r : ContinuousAt (fun x => wave b (-t) (otherSlope t) (-x)) (-y) := by
      have u : ContinuousAt (wave b (-t) (otherSlope t)) (- -y) := by
        rw [neg_neg]
        exact (wave_analytic h.symmetric h.slope j).continuousAt
      exact u.comp (f:=fun x : ℝ => -x) (by fun_prop)
    have k : wave b (-t) (otherSlope t) (- -y)≠0 := by rwa [neg_neg]
    filter_upwards [isOpen_Ioo.eventually_mem (neg_in j),r.eventually_ne k] with z a m
    exact by_contra fun q => m (l z a q)
  have f : AnalyticOnNhd ℝ (wave b t 1) Global.J :=
    fun _ k => wave_analytic h zero_lt_one k
  exact v (f.eqOn_of_preconnected_of_eventuallyEq (g:=fun _ => 0)
    (fun _ _ => analyticAt_const) isPreconnected_Ioo (neg_in j) e i)

theorem Region.wr_analytic (h : Region b t) (i : x ∈ Global.J) :
    AnalyticAt ℝ (fun c => wr c t x) b := by
  have j := neg_in i
  have f := ((h.wave_ext zero_lt_one (Ioo_subset_Ico_self i)).joint i.1.le)
  have g := ((h.symmetric.wave_ext h.slope (Ioo_subset_Ico_self j)).joint j.1.le)
  have l := ((h.current_ext zero_lt_one (Ioo_subset_Ico_self i)).joint i.1.le)
  have r := ((h.symmetric.current_ext h.slope (Ioo_subset_Ico_self j)).joint j.1.le)
  exact (f.mul r.neg).sub (l.mul g)

theorem compare_zero (b t κ x : ℝ) : compare b t κ b x=0 := by
  unfold compare cross
  ring

theorem combine (c : ℝ) (d : wr b t x=0) :
    wave b t 1 x*wave c t 1 x * compare b (-t) (otherSlope t) c (-x) +
    wave b (-t) (otherSlope t) (-x)*wave c (-t) (otherSlope t) (-x) * compare b t 1 c x =
    -(wave b t 1 x*wave b (-t) (otherSlope t) (-x))*wr c t x := by
  unfold compare wr cross reflect opposite at *
  linear_combination wave c t 1 x * wave c (-t) (otherSlope t) (-x) * d

theorem crossing_at (h : Region b t) (i : x ∈ Global.J) (d : wr b t x=0)
    (v : wave b t 1 x≠0) (w : wave b (-t) (otherSlope t) (-x)≠0) :
    deriv (fun c => wr c t x) b≠0 := by
  have j := neg_in i
  have f := ((h.wave_ext zero_lt_one (Ioo_subset_Ico_self i)).joint i.1.le).differentiableAt.hasDerivAt
  have g := ((h.symmetric.wave_ext h.slope (Ioo_subset_Ico_self j)).joint j.1.le).differentiableAt.hasDerivAt
  have l := ((h.compare_ext zero_lt_one (Ioo_subset_Ico_self i)).joint i.1.le).differentiableAt.hasDerivAt
  have r := ((h.symmetric.compare_ext h.slope (Ioo_subset_Ico_self j)).joint j.1.le).differentiableAt.hasDerivAt
  have e := (((f.const_mul (wave b t 1 x)).fun_mul r).fun_add
    ((g.const_mul (wave b (-t) (otherSlope t) (-x))).fun_mul l))
  have o := ((h.wr_analytic i).differentiableAt.hasDerivAt.const_mul
    (-(wave b t 1 x*wave b (-t) (otherSlope t) (-x))))
  have z := e.unique (o.congr_of_eventuallyEq (Eventually.of_forall (fun c => combine c d)))
  intro n
  simp only [compare_zero,mul_zero,zero_add,n] at z
  exact (add_pos (mul_pos (mul_self_pos.mpr v) (compare_positive h.symmetric h.slope j w))
    (mul_pos (mul_self_pos.mpr w) (compare_positive h zero_lt_one i v))).ne' z

theorem crossing (h : Region b t) (i : x ∈ Global.J) (d : wr b t x=0) :
    deriv (fun c => wr c t x) b≠0 := by
  obtain ⟨y,j,v,w⟩ := h.section
  have e : (fun c => wr c t x) =ᶠ[𝓝 b] (fun c => wr c t y) :=
    h.line.mono fun _ l => wr_same l i j
  rw [e.deriv_eq]
  exact crossing_at h j ((wr_same h j i).trans d) v w

#print axioms crossing
end PC3461.Bifurcation
end
