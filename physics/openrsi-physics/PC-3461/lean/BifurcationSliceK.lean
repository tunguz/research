import SturmFiber

/- A constant-K slice transverse to the resonance graph admits the
initial defect as a signed analytic coordinate. The slice is taken on
the full two-dimensional analytic family, not only the affine locus. -/
open Set Metric Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 250000
noncomputable section
namespace PC3461.Bifurcation
open AdSResponse AdSSection Match Negative
attribute [local fun_prop] analyticAt_fst analyticAt_snd AnalyticAt.prod

variable {n : ℕ} {u : Root} {K b t : ℝ} {B : ℝ × ℝ → ℝ}

theorem spinAt_ne (i : t ∈ tilts n) (p : t≠0) : deriv (spinAt n) t≠0 := by
  rcases lt_or_gt_of_ne p with h|h
  · have d := spinAt_d (n:=n) (show -t ∈ Ioo 0 (cut n) from
      ⟨neg_pos.mpr h,(abs_of_neg h).symm.trans_lt (tilts_iff.mp i)⟩)
    have a := (spinAt_analytic (lower_tilt i (abs_neg t).le)).differentiableAt.hasDerivAt
    have q := a.comp t (hasDerivAt_id' t).neg
    have e : spinAt n =ᶠ[𝓝 t] spinAt n ∘ (fun x => -x) := by
      filter_upwards [(tilts_open n).eventually_mem i] with y j
      exact (spinAt_neg j).symm
    rw [(q.congr_of_eventuallyEq e).deriv]
    exact mul_ne_zero d.ne (by norm_num)
  exact (spinAt_d ⟨h,(abs_of_pos h).symm.trans_lt (tilts_iff.mp i)⟩).ne

theorem Branch.spin_trace (s : Branch u n b t B) :
    (fun x => (family B (x,0)).2.2) =ᶠ[𝓝 t] spinAt n := by
  have p : Tendsto (fun x : ℝ => (x,(0:ℝ))) (𝓝 t) (𝓝 (t,0)) := by
    exact (show Continuous (fun x : ℝ => (x,(0:ℝ))) by fun_prop).tendsto t
  have q := s.analytic.continuousAt.tendsto.prodMk_nhds continuous_fst.continuousAt.tendsto
  rw [s.center] at q
  filter_upwards [p.eventually (q.eventually s.region.near),p.eventually s.solutions]
    with x h o
  obtain ⟨v,e,_,_,_,_,r⟩ := o.2
  have i : Resonance (B (x,0)) x n := ⟨h,v,e,r rfl⟩
  rw [spinAt,i.graph]
  exact add_zero _

theorem Branch.fixed_spin (s : Branch u n b t B) (i : t ∈ tilts n)
    (p : t≠0) (q : u.val.2.2=K) :
    ∃ L : ℝ → ℝ, AnalyticAt ℝ L 0 ∧ L 0=t ∧
      ∀ᶠ z : ℝ × ℝ in 𝓝 (t,0), (family B z).2.2=K ↔ z.1=L z.2 := by
  let F := fun z : Nodal.Frame => (family B (z.1,z.2.1)).2.2-K
  let V := fun e : ℝ => (e,(0:ℝ),(0:ℝ))
  let W := fun z : ℝ × ℝ => (z.1,V z.2)
  have a : AnalyticAt ℝ F (t,V 0) := by
    have y := s.parametrization.1.comp (f:=fun z : Nodal.Frame => (z.1,z.2.1))
      (x:=(t,V 0)) (by fun_prop)
    unfold F
    exact ((analyticAt_snd.comp (analyticAt_snd.comp y))).sub analyticAt_const
  have r : F (t,V 0)=0 := sub_eq_zero.mpr
    ((congrArg (fun z : Triple => z.2.2) s.parametrization.2).trans q)
  have d : deriv (fun x => F (x,V 0)) t≠0 := by
    have h := (spinAt_analytic i).differentiableAt.hasDerivAt.congr_of_eventuallyEq s.spin_trace
    exact (h.sub_const K).deriv.trans_ne (spinAt_ne i p)
  obtain ⟨g,j,h,v⟩ := Nodal.shifted a r d
  have l : Tendsto W (𝓝 (t,0)) (𝓝 (t,V 0)) :=
    (show Continuous W by unfold W V; fun_prop).tendsto _
  refine ⟨g ∘ V,j.comp (x:=0) (f:=V) (by unfold V; fun_prop),h,?_⟩
  filter_upwards [l.eventually v] with z u'
  exact sub_eq_zero.symm.trans u'

#print axioms spinAt_ne
#print axioms Branch.fixed_spin
end PC3461.Bifurcation
end
