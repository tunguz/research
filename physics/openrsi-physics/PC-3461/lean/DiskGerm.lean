import DiskInward

/- Analytic extension of *all four* fields. A local primitive for the
twist is supplied by the two flux laws and the acceleration equation. -/
open Set Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace PC3461.Disk
open AdSOrbit Global

variable {s g p κ K : ℝ} {G P Q : ℝ → ℝ} {a : Space}

def momentum (G P Q : ℝ → ℝ) (x : ℝ) :=
  flux Q G x + flux Q P x - (2/3)*deriv Q x + (2/3)*x

theorem primitive (h : Germ g p κ K G P Q) (hg : 0 < g) (hp : 0 < p) :
    AnalyticAt ℝ (momentum G P Q) 0 ∧
    ∀ᶠ x in 𝓝 (0:ℝ), HasDerivAt (momentum G P Q) (K/(G x*P x^2)) x := by
  have gn : G 0 ≠ 0 := h.g0.symm ▸ hg.ne'
  have pn : P 0 ≠ 0 := h.p0.symm ▸ hp.ne'
  constructor
  · have u := h.aq.fun_mul (h.ag.deriv.fun_div h.ag gn)
    have v := h.aq.fun_mul (h.ap.deriv.fun_div h.ap pn)
    exact ((u.fun_add v).fun_sub (analyticAt_const.fun_mul h.aq.deriv)).fun_add
      (analyticAt_const.fun_mul analyticAt_id)
  · filter_upwards [h.acc,h.u,h.v] with x q u v
    exact (((u.add v).sub (q.const_mul (2/3))).add
      ((hasDerivAt_id' x).const_mul (2/3))).congr_deriv (by ring)

theorem right_constant {f : ℝ → ℝ} (c : ContinuousWithinAt f (Ioi 0) 0)
    (h : ∀ᶠ t in 𝓝[>] (0:ℝ), HasDerivAt f 0 t) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), f t = f 0 := by
  obtain ⟨r,hr,d⟩ := (nhdsGT_basis_of_exists_gt (exists_gt (0:ℝ))).eventually_iff.mp h
  have pos := Ioo_mem_nhdsGT hr
  filter_upwards [pos] with t ht
  apply tendsto_nhds_unique_of_eventuallyEq (tendsto_const_nhds (x := f t)) c
  filter_upwards [pos] with z hz
  exact isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun x hx => (d hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (d hx).deriv) ht hz

/-- Right-sided analytic representatives in the inward coordinate.
The sign on the physical twist rate changes at the other end. -/
structure Extension (a : Space) (s : ℝ) (G P Q W : ℝ → ℝ) : Prop where
  germ : Germ (a.G (-s)) (a.P (-s)) (slope s a.Q) a.K G P Q
  aw : AnalyticAt ℝ W 0
  w0 : W 0 = a.ω (-s)
  eg : G =ᶠ[𝓝[>] 0] shift s a.G
  ep : P =ᶠ[𝓝[>] 0] shift s a.P
  eq : Q =ᶠ[𝓝[>] 0] shift s a.Q
  ew : W =ᶠ[𝓝[>] 0] shift s a.ω
  dw : ∀ᶠ x in 𝓝 (0:ℝ), HasDerivAt W
    (Real.sqrt a.K / (G x * P x^2) * s) x

theorem extension (h : Twisted a) (hs : s^2 = 1) :
    ∃ G P Q W, Extension a s G P Q W := by
  have hg := a.model.pg _ (endpoint hs)
  have hp := a.model.pp _ (endpoint hs)
  obtain ⟨G,P,Q,_,germ,_,_,unique⟩ := AdSResolution.axis hg hp (start a.model hs).1 a.K
  obtain ⟨eg,ep,eq⟩ := unique _ _ _ _ (inward a.model hs)
  obtain ⟨an,der⟩ := primitive germ hg hp
  let F := momentum G P Q
  let W := fun x => a.ω (-s) + (F x-F 0)/Real.sqrt a.K * s
  have root := (Real.sqrt_pos.mpr h.pos).ne'
  have sq := Real.sq_sqrt h.pos.le
  have aw : AnalyticAt ℝ W 0 :=
    analyticAt_const.fun_add (((an.fun_sub analyticAt_const).fun_div analyticAt_const root).fun_mul
      analyticAt_const)
  have dw : ∀ᶠ x in 𝓝 (0:ℝ), HasDerivAt W (Real.sqrt a.K / (G x*P x^2) * s) x := by
    filter_upwards [der,germ.pg,germ.pp] with x dx pg pp
    refine ((((dx.sub_const (F 0)).div_const (Real.sqrt a.K)).mul_const s).const_add
      (a.ω (-s))).congr_deriv ?_
    field_simp
    rw [sq]
  have w0 : W 0 = a.ω (-s) := by simp [W]
  refine ⟨G,P,Q,W,germ,aw,w0,eg,ep,eq,?_,dw⟩
  have d : ∀ᶠ x in 𝓝[>] (0:ℝ),
      HasDerivAt (fun t => W t - shift s a.ω t) 0 x := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ)<2),eg,ep,
      dw.filter_mono nhdsWithin_le_nhds] with x hx g p d
    rw [g,p] at d
    exact (d.fun_sub ((h.law _ (maps' hs hx)).comp x (dpt s x))).congr_deriv (sub_self _)
  have c := ((smooth hs h.smooth).continuousOn 0 (by constructor <;> norm_num)).mono_of_mem_nhdsWithin
    (Icc_mem_nhdsGT (by norm_num : (0:ℝ)<2))
  have e := right_constant (aw.continuousAt.continuousWithinAt.sub c) d
  filter_upwards [e] with x hx
  simpa [Pi.sub_apply,w0,shift,pt,sub_eq_zero] using hx

#print axioms primitive
#print axioms extension
end PC3461.Disk
end
