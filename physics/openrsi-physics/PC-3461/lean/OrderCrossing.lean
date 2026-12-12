import OrderScaled

/- Every simple zero continues as a unique analytic location function
in the original three parameters, restricted to actual solutions. -/
open Set Metric Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 500000
noncomputable section
namespace PC3461.Nodal
open AdSResponse AdSSection Match Negative
attribute [local fun_prop] analyticAt_fst analyticAt_snd AnalyticAt.prod

variable {t : ℝ} {u : Root}

theorem shifted {b : Triple} {F : Frame → ℝ}
    (a : AnalyticAt ℝ F (t,b)) (z : F (t,b)=0)
    (d : deriv (fun x => F (x,b)) t ≠ 0) :
    ∃ g : Triple → ℝ, AnalyticAt ℝ g b ∧ g b=t ∧
      ∀ᶠ q : Frame in 𝓝 (t,b), F q=0 ↔ q.1=g q.2 := by
  let T : Frame → Frame := fun p => (F (t+p.1,p.2)-F (t,p.2),p.2)
  have u : AnalyticAt ℝ (fun p : Frame => F (t+p.1,p.2)) (0,b) :=
    (show AnalyticAt ℝ F (t+(0:ℝ),b) by simpa using a).comp
      (x:=(0,b)) (f:=fun p : Frame => (t+p.1,p.2)) (by fun_prop)
  have v : AnalyticAt ℝ (fun p : Frame => F (t,p.2)) (0,b) :=
    a.comp (x:=(0,b)) (f:=fun p : Frame => (t,p.2)) (by fun_prop)
  have an : AnalyticAt ℝ T (0,b) := (u.sub v).prod analyticAt_snd
  have m (y : Triple) : T (0,y)=(0,y) := by simp [T]
  have y : deriv (fun x => (T (x,b)).1) 0 ≠ 0 := by
    have h : AnalyticAt ℝ (fun x => F (x,b)) t := a.comp (f:=fun x => (x,b)) (by fun_prop)
    have j := h.differentiableAt.hasDerivAt.comp_of_eq 0
      ((hasDerivAt_id' (0:ℝ)).const_add t) (by simp)
    exact (j.sub_const (F (t,b))).deriv.trans_ne (mul_ne_zero d one_ne_zero)
  obtain ⟨I,i,l,r⟩ := AdSInverse.invert an (Eventually.of_forall m) y
  have p : I (0,b)=(0,b) := by simpa only [m] using l.self_of_nhds
  let J := fun y : Triple => (-F (t,y),y)
  have j : J b=(0,b) := by simp [J,z]
  have c : AnalyticAt ℝ J b :=
    (a.comp (f:=fun y => (t,y)) (analyticAt_const.prod analyticAt_id)).neg.prod analyticAt_id
  have e : AnalyticAt ℝ (I ∘ J) b := (show AnalyticAt ℝ I (J b) by rw [j]; exact i).comp c
  let g := fun y => t+(I (J y)).1
  refine ⟨g,analyticAt_const.add (analyticAt_fst.comp e),by simp [g,j,p],?_⟩
  have k : Tendsto (fun q : Frame => (q.1-t,q.2)) (𝓝 (t,b)) (𝓝 (0,b)) := by
    simpa using (show Continuous (fun q : Frame => (q.1-t,q.2)) by fun_prop).tendsto (t,b)
  have h : Tendsto (fun q : Frame => J q.2) (𝓝 (t,b)) (𝓝 (0,b)) := by
    rw [← j]
    exact c.continuousAt.tendsto.comp (continuous_snd.tendsto (t,b))
  filter_upwards [k.eventually l,h.eventually r] with q lq rq
  constructor
  · intro zq
    have b : T (q.1-t,q.2)=J q.2 := by simp [T,J,zq]
    rw [b] at lq
    simp [g,lq]
  intro qg
  have w : (I (J q.2)).2=q.2 :=
    show (T (I (J q.2))).2=(J q.2).2 from congrArg Prod.snd rq
  have f : F (t+(I (J q.2)).1,(I (J q.2)).2)-F (t,(I (J q.2)).2)= -F (t,q.2) :=
    congrArg Prod.fst rq
  unfold g at qg
  rw [w,← qg] at f
  simpa using f

theorem crossing (h : nonlinear u) (z : t ∈ zeros u) :
    ∃ g : Triple → ℝ, AnalyticAt ℝ g u.val ∧ g u.val=t ∧
      ∀ᶠ p : Sample in 𝓝 (t,u), p.1 ∈ zeros p.2 ↔ p.1=g p.2.val := by
  obtain ⟨F,a,e⟩ := value_analytic u z.1
  have b : F (t,u.val)=0 := e.self_of_nhds.symm.trans z.2
  have l : Tendsto (fun y => (y,u)) (𝓝 t) (𝓝 (t,u)) := tendsto_id.prodMk_nhds tendsto_const_nhds
  have k : value u =ᶠ[𝓝 t] (fun y => F (y,u.val)) := l.eventually e
  obtain ⟨g,d,i,q⟩ := shifted a b (k.deriv_eq.symm.trans_ne (nonzero_derivative h z))
  refine ⟨g,d,i,?_⟩
  have m : ContinuousAt (@Prod.fst ℝ Root) (t,u) := continuous_fst.continuousAt
  filter_upwards [e,m.eventually (isOpen_Ioo.eventually_mem z.1),
    (ambient_cont.continuousAt (x:=(t,u))).eventually q] with p ep jp cp
  change (p.1∈Ioo (0:ℝ) 1 ∧ value p.2 p.1=0) ↔ _
  rw [and_iff_right jp,ep,cp]
  rfl

#print axioms crossing
end PC3461.Nodal
end
