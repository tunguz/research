import BifurcationModel

/- Linear modes from a regular left launch. The first-order balance
fixes the integration constant in the divergence equation. -/
open Set Metric Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 250000
noncomputable section
namespace PC3461.Bifurcation
open AdSResponse AdSSection Match Negative
attribute [local fun_prop] analyticAt_fst analyticAt_snd AnalyticAt.prod

def wave (b t κ x : ℝ) := mode (launch b t κ) (coordinate b t κ x)
def curve (b t κ x : ℝ) := bend (launch b t κ) (coordinate b t κ x)
def current (b t κ x : ℝ) := shape t x^3*
  (-10*curve b t κ x/(scale b t κ*b)-3*speed t x*wave b t κ x)

variable {b t κ x : ℝ}

theorem wave_analytic (h : Region b t) (p : 0<κ) (i : x ∈ Global.J) :
    AnalyticAt ℝ (wave b t κ) x :=
  (mode_analytic (h.affine κ) (h.shot p i).1).comp
    (f:=coordinate b t κ) (by unfold coordinate; fun_prop)

theorem curve_d (h : Region b t) (p : 0<κ) (i : x ∈ Global.J) :
    HasDerivAt (curve b t κ) (warp b t x*wave b t κ x*scale b t κ) x := by
  obtain ⟨j,g,_⟩ := h.shot p i
  have d := (bend_d (h.affine κ) j).comp x (coordinate_d b t κ x)
  rw [g] at d
  exact d

theorem wave_balance (h : Region b t) (p : 0<κ) (i : x ∈ Global.J) :
    shape t x*deriv (wave b t κ) x + 3*speed t x*wave b t κ x =
      -10*curve b t κ x/(scale b t κ*b) := by
  obtain ⟨j,_,q,r⟩ := h.shot p i
  have d : deriv (wave b t κ) x=deriv (mode (launch b t κ)) (coordinate b t κ x)*scale b t κ :=
    ((mode_analytic (h.affine κ) j).differentiableAt.hasDerivAt.comp x (coordinate_d b t κ x)).deriv
  have l := balance (h.affine κ) j
  rw [q,r] at l
  rw [d,eq_div_iff (mul_pos (h.scale_pos p) h.pos).ne']
  unfold wave curve
  linear_combination l

theorem current_val (h : Region b t) (p : 0<κ) (i : x ∈ Global.J) :
    current b t κ x=shape t x^4*deriv (wave b t κ) x := by
  rw [current,← wave_balance h p i]
  ring

theorem speed_d (h : Region b t) (x : ℝ) :
    HasDerivAt (speed t) ((-2+6*warp b t x)/b) x := by
  have d := hasDerivAt_id' x
  apply (((d.const_mul 2).const_sub (-t)).fun_add ((d.fun_pow 2).const_mul (3*t))).congr_deriv
  rw [eq_div_iff h.pos.ne']
  unfold warp Kerr.G mid
  ring

theorem current_d (h : Region b t) (p : 0<κ) (i : x ∈ Global.J) :
    HasDerivAt (current b t κ) (weight b t x*shape t x^3*wave b t κ x) x := by
  have d := (wave_analytic h p i).differentiableAt.hasDerivAt
  have l := ((curve_d h p i).const_mul (-10)).div_const (scale b t κ*b)
  refine (((dshape t x).fun_pow 3).fun_mul
    (l.fun_sub (((speed_d h x).const_mul 3).fun_mul d))).congr_deriv ?_
  rw [← wave_balance h p i,weight]
  field_simp [h.pos.ne',(h.scale_pos p).ne']
  ring

theorem wave_start (h : Region b t) (p : 0<κ) : wave b t κ (-1)≠0 := by
  have v := h.pos_data p
  have j := h.affine κ
  have s : Ready (launch b t κ) 0 := Or.inl ⟨rfl,v⟩
  obtain ⟨F,m,e⟩ := start v |>.choose_spec
  have o : Tendsto (fun u => (u,launch b t κ)) (𝓝[>] (0:ℝ)) (𝓝 ((0:ℝ),launch b t κ)) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds tendsto_const_nhds
  have w : Tendsto (shot (launch b t κ)) (𝓝[>] 0) (𝓝 (axis (launch b t κ))) := by
    have k := e _ (mem_ball_self m)
    rw [← k.1]
    apply ((k.2.2.1 _ ⟨neg_lt_zero.mpr m,m⟩).continuousAt.tendsto.comp o).congr'
    filter_upwards [Ioo_mem_nhdsGT m] with u i
    exact (k.2.2.2 u i).shot.symm
  have lim {f : Data → ℝ → ℝ} (l : Half f 0 (launch b t κ)) :
      Tendsto (f (launch b t κ)) (𝓝[>] 0) (𝓝 (f (launch b t κ) 0)) :=
    (l.smooth le_rfl).continuousWithinAt.tendsto.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
  have q := (show Continuous (fun z : S => z.1.2.2.2) by fun_prop).continuousAt.tendsto.comp w
  have r := (show Continuous (fun z : S => z.1.2.2.1) by fun_prop).continuousAt.tendsto.comp w
  have a := (q.mul (lim (mode_half j s).next)).add
    (((tendsto_const_nhds (x:=(3:ℝ))).mul r).mul (lim (mode_half j s)))
  have d := (tendsto_const_nhds (x:=(-10:ℝ))).mul (lim (bend_half j s))
  have eq := tendsto_nhds_unique_of_eventuallyEq a d (by
    filter_upwards [Ioo_mem_nhdsGT m] with u i
    have r : Can (launch b t κ) u := ⟨_,(e _ (mem_ball_self m)).2.2.2 u i⟩
    have y := balance j r
    simpa only [inward,derivWithin_of_mem_nhds (Ici_mem_nhds i.1)] using! y)
  rw [wave,coordinate,add_neg_cancel,mul_zero]
  intro z
  have y := bend_axis v
  simp only [axis,zero_mul,z,mul_zero,add_zero,y] at eq
  exact (mul_ne_zero (by norm_num) (div_ne_zero one_ne_zero (denom_pos v).ne')) eq.symm

#print axioms wave_balance
#print axioms current_d
#print axioms wave_start
end PC3461.Bifurcation
end
