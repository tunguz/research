import BifurcationSlice

/- Analytic removal of the zero of the second jet at the Kerr
parameters, in the four-parameter family of single-axis shoots. -/
open Set Metric Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 250000
noncomputable section
namespace PC3461.Bifurcation
open AdSResponse AdSSection Match Negative
attribute [local fun_prop] analyticAt_fst analyticAt_snd AnalyticAt.prod

def vary (a : Data) (t : ℝ) : Data := (a.1,a.2.1,a.2.2.1,a.2.2.2+t)

def bend (a : Data) (x : ℝ) :=
  limUnder (𝓝[≠] (0:ℝ)) (fun t => raw (vary a t) x/gap (vary a t))

def mode (a : Data) (x : ℝ) := inward bend a x/Nodal.atStart a x

theorem vary_zero (a : Data) : vary a 0=a := by simp [vary]

theorem varies (a : Data) : Tendsto (vary a) (𝓝[≠] 0) (𝓝 a) := by
  have c : Continuous (vary a) := by unfold vary; fun_prop
  simpa only [vary_zero] using c.continuousAt.continuousWithinAt.tendsto
    (x:=0) (s:={(0:ℝ)}ᶜ)

theorem varies_ne (a : Data) : ∀ᶠ t in 𝓝[≠] (0:ℝ), gap (vary a t)≠0 := by
  by_cases h : gap a=0
  · filter_upwards [self_mem_nhdsWithin] with t i
    rw [show gap (vary a t)=gap a+t by unfold gap vary; ring,h,zero_add]
    exact i
  have c : Continuous gap := by unfold gap Nodal.kerr; fun_prop
  exact (varies a).eventually (c.continuousAt.eventually_ne h)

variable {a : Data} {x : ℝ}

theorem normalized (r : Ready a x) (n : gap a≠0) : bend a x=raw a x/gap a := by
  obtain ⟨F,b,e⟩ := r.raw
  have j := (tendsto_const_nhds (x:=x)).prodMk_nhds (varies a)
  have c : Continuous gap := by unfold gap Nodal.kerr; fun_prop
  apply Tendsto.limUnder_eq
  rw [e.self_of_nhds r.nonneg]
  refine ((b.continuousAt.tendsto.comp j).div ((c.tendsto a).comp (varies a)) n).congr' ?_
  filter_upwards [j.eventually e] with t h
  exact congrArg (· / _) (h r.nonneg).symm

theorem bend_axis (p : positive a) : bend a 0=1/denom a := by
  apply Tendsto.limUnder_eq
  apply tendsto_const_nhds.congr'
  filter_upwards [varies_ne a] with t h
  rw [raw_axis (a:=vary a t) p,div_right_comm,div_self h]
  rfl

private theorem divided {H : Input → ℝ} (h : affine a) (b : AnalyticAt ℝ H (x,a)) :
    ∃ F : Input → ℝ, AnalyticAt ℝ F (x,a) ∧ ∀ᶠ z in 𝓝 (x,a),
      H z-H (project z)=gap z.2*F z := by
  let e : Input := (0,0,0,0,1)
  let u := (x,a)
  let m : Input → Input × Input := fun z => (z-u,project z-u)
  have j : m u=0 := by simp [m,u,project,h.fixed]
  have c : AnalyticAt ℝ m u :=
    (analyticAt_id.sub analyticAt_const).prod ((project_analytic u).sub analyticAt_const)
  obtain ⟨D,i,l⟩ := Nodal.Difference.factor b e
  rw [← j] at i l
  refine ⟨D ∘ m,i.comp c,?_⟩
  filter_upwards [c.continuousAt.eventually l] with z q
  have w := q (gap z.2) (by
    simp only [m,sub_sub_sub_cancel_right]
    ext <;> simp [project,projected,gap,e])
  simpa only [m,u,Function.comp_apply,show ∀ y : Input, (x,a)+(y-(x,a))=y from
    fun y => by rw [add_comm,sub_add_cancel]] using w

theorem bend_extension (h : affine a) (r : Ready a x) :
    ∃ F : Input → ℝ, AnalyticAt ℝ F (x,a) ∧ ∀ᶠ z in 𝓝 (x,a), 0≤z.1 →
      raw z.2 z.1=gap z.2*F z := by
  obtain ⟨H,v,e⟩ := r.raw
  obtain ⟨F,b,l⟩ := divided h v
  have t : Tendsto project (𝓝 (x,a)) (𝓝 (x,a)) := by
    simpa only [show project (x,a)=(x,a) by rw [project,h.fixed]] using
      (project_analytic (x,a)).continuousAt.tendsto
  refine ⟨F,b,?_⟩
  filter_upwards [l,e,t.eventually e,t.eventually r.near,
    (continuous_snd.tendsto (x,a)).eventually h.near] with z d f j k i m
  have zero : H (project z)=0 := (j m).symm.trans (i.zero (k m))
  rw [zero,sub_zero] at d
  exact (f m).trans d

theorem bend_half (h : affine a) (r : Ready a x) : Half bend x a := by
  obtain ⟨F,b,l⟩ := bend_extension h r
  refine ⟨F,b,?_⟩
  filter_upwards [b.eventually_analyticAt,eventually_eventually_nhds.mpr l] with z u e m
  have c := (tendsto_const_nhds (x:=z.1)).prodMk_nhds (varies z.2)
  apply Tendsto.limUnder_eq
  refine (u.continuousAt.tendsto.comp c).congr' ?_
  filter_upwards [c.eventually e,varies_ne z.2] with t j n
  exact ((congrArg (· / gap (vary z.2 t)) (j m)).trans (mul_div_cancel_left₀ _ n)).symm

theorem mode_half (h : affine a) (r : Ready a x) : Half mode x a := by
  obtain ⟨F,b,l⟩ := (bend_half h r).next
  obtain ⟨G,c,e⟩ := r.warp
  have j : G (x,a)≠0 := (e.self_of_nhds r.nonneg).symm.trans_ne r.warp_pos.ne'
  refine ⟨_,b.div c j,?_⟩
  filter_upwards [l,e] with z f g m
  exact congrArg₂ (· / ·) (f m) (g m)

#print axioms normalized
#print axioms bend_axis
#print axioms bend_half
#print axioms mode_half
end PC3461.Bifurcation
end
