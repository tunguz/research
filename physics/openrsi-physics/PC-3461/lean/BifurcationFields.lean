import BifurcationPositions

/- Joint analytic extensions at every point of the fixed interval,
including both axes, for all three profiles and all their jets.
Consequently all jets vary in the uniform norm. -/
open Set Metric Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 250000
noncomputable section
namespace PC3461.Bifurcation
open AdSResponse AdSSection Match Negative
attribute [local fun_prop] analyticAt_fst analyticAt_snd AnalyticAt.prod
open Nodal

def Joint (f : Root → ℝ → ℝ) :=
  ∀ (u : Root) (x : ℝ), x ∈ Global.I →
    ∃ H : Frame → ℝ, AnalyticAt ℝ H (x,u.val) ∧
      ∀ᶠ p : Sample in 𝓝 (x,u), p.1 ∈ Global.I → f p.2 p.1=H (ambient p)

variable {f : Root → ℝ → ℝ}

theorem from_physical (h : ∀ u x, x ∈ segment u → Fits f x u) (k : ℕ) :
    Joint (fun u x => slope₀ u^k * f u (here u x)) := by
  intro u x i
  obtain ⟨l,_,a,_,j⟩ := ends u
  let scale' := fun y => 2/l y
  let T := fun p : Frame => ((p.1+1)/scale' p.2,p.2)
  have v : scale' u.val=slope₀ u := by unfold scale' slope₀; rw [j.self_of_nhds.1]
  have y : AnalyticAt ℝ (fun p : Frame => scale' p.2) (x,u.val) := by
    have s : 0<l u.val := (pos u).trans_eq j.self_of_nhds.1.symm
    exact (analyticAt_const.div (a.comp (f:=@Prod.snd ℝ Triple) (x:=(x,u.val)) analyticAt_snd) s.ne')
  have d : AnalyticAt ℝ T (x,u.val) := by
    exact (((analyticAt_fst.add analyticAt_const).div y (v.trans_ne (slope₀_pos u).ne')).prod analyticAt_snd)
  obtain ⟨H,b,e⟩ := h u _ (here_maps u i)
  have r : T (x,u.val)=(here u x,u.val) := by simp only [T,here,v]
  rw [← r] at b
  refine ⟨fun p => scale' p.2^k * H (T p),(y.pow k).mul (b.comp d),?_⟩
  let M := fun p : Sample => (here p.2 p.1,p.2)
  have c : Continuous M := by
    have s := slope₀_cont
    unfold M here
    fun_prop (disch := intro z; exact (slope₀_pos _).ne')
  filter_upwards [(c.tendsto (x,u)).eventually e,(continuous_snd.tendsto (x,u)).eventually j]
    with p g w m
  have q : scale' p.2.val=slope₀ p.2 := by unfold scale' slope₀; rw [w.1]
  have o := g (here_maps p.2 m)
  simp only [ambient,M] at o
  rw [o]
  simp only [ambient,T,q,here]

theorem jointG : Joint fixedG := by
  simpa only [pow_zero,one_mul] using! from_physical (f:=Nodal.warp) (fun u _ i => Nodal.family u i) 0

theorem jointP : Joint fixedP := by
  simpa only [pow_zero,one_mul] using! from_physical (f:=fun v => (prof v).p)
    (fun v _ i => Positions.p_family v i) 0

theorem jointQ : Joint fixedQ :=
  from_physical (f:=Nodal.area) (fun v _ i => Positions.q_family v i) 2

theorem Joint.next (h : Joint f) : Joint (fun u => derivWithin (f u) Global.I) := by
  intro u x i
  obtain ⟨H,a,e⟩ := h u x i
  let F := fun p : Frame => fderiv ℝ H p (1,0)
  have m : AnalyticAt ℝ F (x,u.val) :=
    ((ContinuousLinearMap.apply ℝ ℝ ((1,0):Frame)).analyticAt _).comp a.fderiv
  have c : ContinuousAt ambient (x,u) := ambient_cont.continuousAt
  refine ⟨F,m,?_⟩
  filter_upwards [eventually_eventually_nhds.mpr e,c.eventually a.eventually_analyticAt]
    with p j b l
  have d : HasDerivAt (fun t => H (t,p.2.val)) (F (ambient p)) p.1 :=
    b.differentiableAt.hasFDerivAt.comp_hasDerivAt (f:=fun t => (t,p.2.val)) p.1
      ((hasDerivAt_id' _).prodMk (hasDerivAt_const _ _))
  have r : Tendsto (fun t => (t,p.2)) (𝓝 p.1) (𝓝 p) := tendsto_id.prodMk_nhds tendsto_const_nhds
  have y : f p.2 =ᶠ[𝓝[Global.I] p.1] (fun t => H (t,p.2.val)) := by
    filter_upwards [(r.eventually j).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin]
      with t jt lt
    exact jt lt
  exact (d.hasDerivWithinAt.congr_of_eventuallyEq_of_mem y l).derivWithin
    (uniqueDiffOn_Icc (by norm_num : (-1:ℝ)<1) _ l)

theorem Joint.iterate (h : Joint f) (n : ℕ) :
    Joint (fun u => iteratedDerivWithin n (f u) Global.I) := by
  induction n with
  | zero => simpa only [iteratedDerivWithin_zero] using! h
  | succ n ih => simpa only [iteratedDerivWithin_succ] using! ih.next

theorem Joint.cont (h : Joint f) :
    Continuous (fun p : Root × Global.I => f p.1 p.2.val) := by
  let L := fun p : Root × Global.I => (p.2.val,p.1)
  have l : Continuous L := by unfold L; fun_prop
  apply continuous_iff_continuousAt.mpr
  intro p
  obtain ⟨H,a,e⟩ := h p.1 _ p.2.property
  apply (a.continuousAt.comp (f:=ambient ∘ L) (x:=p)
    (ambient_cont.comp l).continuousAt).congr_of_eventuallyEq
  filter_upwards [(l.tendsto p).eventually e] with y j
  exact j y.2.property

def Joint.map (h : Joint f) (n : ℕ) (u : Root) : C(Global.I,ℝ) :=
  ⟨fun x => iteratedDerivWithin n (f u) Global.I x.val,
    (h.iterate n).cont.comp (f:=fun x => (u,x)) (by fun_prop)⟩

theorem Joint.map_cont (h : Joint f) (n : ℕ) : Continuous (h.map n) :=
  ContinuousMap.continuous_of_continuous_uncurry _ (h.iterate n).cont

#print axioms jointG
#print axioms jointP
#print axioms jointQ
#print axioms Joint.map_cont
end PC3461.Bifurcation
end
