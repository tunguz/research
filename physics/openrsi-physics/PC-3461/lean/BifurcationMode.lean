import BifurcationDivide

/- The divided boundary pairs satisfy a common first-order linear
system, including on the Kerr sheet where the division is removable. -/
open Set Metric Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 250000
noncomputable section
namespace PC3461.Bifurcation
open AdSResponse AdSSection Match Negative
attribute [local fun_prop] analyticAt_fst analyticAt_snd AnalyticAt.prod

variable {a : Data} {x : ℝ}

theorem shot_near (p : Can a x) : ∀ᶠ t in 𝓝 x, Can a t :=
  (show Tendsto (fun t => (t,a)) (𝓝 x) (𝓝 (x,a)) from
    tendsto_id.prodMk_nhds tendsto_const_nhds).eventually (Nodal.propagation p).2

theorem shot_flow (p : Can a x) : Flow a.2.2.2 (shot a) x := by
  have l := p.choose_spec.time
  obtain ⟨y,⟨w,h⟩,i⟩ := (((shot_near p).filter_mono (nhdsWithin_le_nhds (s:=Ioi x))).and
    (show ∀ᶠ y in 𝓝[>] x, x<y from self_mem_nhdsWithin)).exists
  refine (h.flow x ⟨l,i.le⟩).congr ?_
  filter_upwards [Ioo_mem_nhds l i] with t j
  exact (h.shrink j.1 j.2.le).shot

theorem shot_energy (p : Can a x) : energy a.2.2.2 (shot a x)=0 := by
  rw [p.choose_spec.shot]
  exact p.choose_spec.energy

theorem shot_g (p : Can a x) : Nodal.atStart a x=(shot a x).1.1 :=
  ite_eq_right p.choose_spec.time.ne'

theorem mode_analytic (h : affine a) (p : Can a x) : AnalyticAt ℝ (mode a) x :=
  ((mode_half h (.inr p)).actual p.choose_spec.time).comp
    (f:=fun t => (t,a)) (analyticAt_id.prod analyticAt_const)

theorem bend_analytic (h : affine a) (p : Can a x) : AnalyticAt ℝ (bend a) x :=
  ((bend_half h (.inr p)).actual p.choose_spec.time).comp
    (f:=fun t => (t,a)) (analyticAt_id.prod analyticAt_const)

theorem bend_d (h : affine a) (p : Can a x) :
    HasDerivAt (bend a) ((shot a x).1.1*mode a x) x := by
  apply (bend_analytic h p).differentiableAt.hasDerivAt.congr_deriv
  rw [mode,shot_g p,mul_div_cancel₀ _ (shot_flow p).1.1.ne',inward,
    derivWithin_of_mem_nhds (Ici_mem_nhds p.choose_spec.time)]

theorem normalized_B (p : Can a x) (n : gap a≠0) : bend a x=B (shot a x)/gap a := by
  rw [normalized (.inr p) n,raw_inside p]

theorem normalized_W (p : Can a x) (n : gap a≠0) : mode a x=W (shot a x)/gap a := by
  have e : bend a =ᶠ[𝓝 x] fun y => B (shot a y)/gap a :=
    (shot_near p).mono fun _ i => normalized_B i n
  have d := ((W_flow (shot_flow p)).div_const (gap a)).congr_of_eventuallyEq e
  rw [mode,shot_g p,inward,derivWithin_of_mem_nhds (Ici_mem_nhds p.choose_spec.time),d.deriv]
  field_simp [(shot_flow p).1.1.ne']

theorem jets (h : affine a) (p : Can a x) :
    B (shot a x)=gap a*bend a x ∧ W (shot a x)=gap a*mode a x := by
  have e : B ∘ shot a =ᶠ[𝓝 x] fun _ => 0 :=
    (shot_near p).mono fun _ i => (raw_inside i).symm.trans (h.zero (.inr i))
  have j := (W_flow (shot_flow p)).unique
    ((hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq e)
  rw [h.2,zero_mul,zero_mul]
  exact ⟨e.self_of_nhds,(mul_eq_zero.mp j).resolve_left (shot_flow p).1.1.ne'⟩

theorem pairs (h : affine a) (p : Can a x) :
    ∀ᶠ z in 𝓝 (x,a), B (shot z.2 z.1)=gap z.2*bend z.2 z.1 ∧
      W (shot z.2 z.1)=gap z.2*mode z.2 z.1 := by
  filter_upwards [(Nodal.propagation p).2,(continuous_snd.tendsto (x,a)).eventually h.near]
    with z i e
  by_cases n : gap z.2=0
  · have k : projected z.2=z.2 := by
      have g := sub_eq_zero.mp (show z.2.2.2.2-Nodal.kerr z.2.1 z.2.2.1=0 from n)
      simp only [projected,← g]
    rw [k] at e
    exact jets e i
  rw [normalized_B i n,normalized_W i n,mul_div_cancel₀ _ n,mul_div_cancel₀ _ n]
  exact ⟨rfl,rfl⟩

theorem live_balance (p : Can a x) (n : gap a≠0) :
    (shot a x).1.2.2.2*inward mode a x + 3*(shot a x).1.2.2.1*mode a x = -10*bend a x := by
  have e : mode a =ᶠ[𝓝 x] fun y => W (shot a y)/gap a :=
    (shot_near p).mono fun _ i => normalized_W i n
  have d := ((balance_flow (shot_flow p) (shot_energy p)).div_const (gap a)).congr_of_eventuallyEq e
  rw [inward,derivWithin_of_mem_nhds (Ici_mem_nhds p.choose_spec.time),d.deriv,
    normalized_W p n,normalized_B p n]
  field_simp [(shot_flow p).1.2.2.ne']
  ring

theorem balance (h : affine a) (p : Can a x) :
    (shot a x).1.2.2.2*deriv (mode a) x + 3*(shot a x).1.2.2.1*mode a x = -10*bend a x := by
  have l := p.choose_spec.time
  have w := mode_half h (.inr p)
  have c := (Nodal.propagation p).1.continuousAt
  let v := fun z : Input => (shot z.2 z.1).1.2.2.2*inward mode z.2 z.1 +
    3*(shot z.2 z.1).1.2.2.1*mode z.2 z.1 - (-10*bend z.2 z.1)
  have d : ContinuousAt v (x,a) := by
    have m := (w.actual l).continuousAt
    have b := ((bend_half h (.inr p)).actual l).continuousAt
    have j := (w.next.actual l).continuousAt
    exact ((c.fst.snd.snd.snd.mul j).add
      ((continuousAt_const.mul c.fst.snd.snd.fst).mul m)).sub (continuousAt_const.mul b)
  have t := (tendsto_const_nhds (x:=x)).prodMk_nhds (varies a)
  have y : v (x,a)=0 := by
    apply tendsto_nhds_unique_of_eventuallyEq (d.tendsto.comp t) tendsto_const_nhds
    filter_upwards [varies_ne a,t.eventually (Nodal.propagation p).2] with _ n i
    exact sub_eq_zero.mpr (live_balance i n)
  simpa only [v,inward,derivWithin_of_mem_nhds (Ici_mem_nhds l),sub_eq_zero] using y

#print axioms pairs
#print axioms bend_d
#print axioms balance
end PC3461.Bifurcation
end
