import BifurcationJets

/- Evaluate the axis jets of any analytic launch using the limits
of its regular flow equations. -/
open Set Metric Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 250000
noncomputable section
namespace PC3461.Bifurcation
open AdSResponse AdSSection Match Negative
attribute [local fun_prop] analyticAt_fst analyticAt_snd AnalyticAt.prod

def gap (a : Data) := a.2.2.2-Nodal.kerr a.1 a.2.1
def denom (a : Data) := 2*a.1*a.2.1*a.2.2.1^2

theorem denom_pos {a : Data} (p : positive a) : 0<denom a := by
  obtain ⟨g,q,s⟩ := p
  unfold denom
  positivity

private theorem at_zero {f g : ℝ → ℝ} (c : ContinuousAt f 0) (d : ContinuousAt g 0)
    (e : f =ᶠ[𝓝[>] 0] g) : f 0=g 0 :=
  tendsto_nhds_unique_of_eventuallyEq c.continuousWithinAt d.continuousWithinAt e

variable {a : Data} {x : ℝ} {w : ℝ → S}

theorem axis_p (h : Launch a w x) :
    a.2.2.1*deriv (P w) 0=a.2.1*(a.2.2.2/(a.1*a.2.1^2)-a.2.1/a.1+2*a.1) := by
  obtain ⟨g,p,_⟩ := position h.germ
  have j : AnalyticAt ℝ (fun t => (w t).2.2) 0 := analyticAt_snd.comp (analyticAt_snd.comp h.germ)
  have pg : 0<G w 0 := by simp [G,h.start,axis,h.pos.1]
  have pp : 0<P w 0 := by simp [P,h.start,axis,h.pos.2.1]
  have e : deriv (fun t => (w t).2.2) 0=a.2.2.2/(G w 0*P w 0^2)-P w 0/G w 0+2*G w 0 := by
    have b := g.continuousAt
    have c := p.continuousAt
    apply at_zero (g:=fun t => a.2.2.2/(G w t*P w t^2)-P w t/G w t+2*G w t)
      j.deriv.continuousAt (by fun_prop (disch := positivity))
    filter_upwards [Ioo_mem_nhdsGT h.time] with t i
    exact (d₂ (d₂ (h.flow _ ⟨i.1,i.2.le⟩).2)).deriv
  have l := h.slope.fun_mul p.deriv.differentiableAt.hasDerivAt
  have r := p.differentiableAt.hasDerivAt.fun_mul j.differentiableAt.hasDerivAt
  have m : (fun t => Q w t*deriv (P w) t) =ᶠ[𝓝[≥] 0] fun t => P w t*(w t).2.2 := by
    filter_upwards [Ico_mem_nhdsGE h.time] with t i
    rcases i.1.eq_or_lt with rfl|z
    · simp [Q,h.start,axis]
    have q : 0<Q w t := (h.flow t ⟨z,i.2.le⟩).1.2.2
    have d : HasDerivAt (P w) (P w t*(w t).2.2/Q w t) t :=
      d₁ (d₂ (d₁ (h.flow t ⟨z,i.2.le⟩).2))
    rw [d.deriv]
    field_simp
  have k := (l.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici _)).symm.trans
    ((r.hasDerivWithinAt.congr_of_eventuallyEq_of_mem m (mem_Ici.mpr le_rfl)).derivWithin
      (uniqueDiffWithinAt_Ici _))
  rw [e] at k
  simpa only [P,G,Q,h.start,axis,zero_mul,mul_zero,add_zero,zero_add] using k

theorem axis_a (h : Launch a w x) :
    a.2.2.1*deriv (G w) 0=a.2.1-2*a.1+2*a.1^2 := by
  obtain ⟨g,p,q⟩ := position h.germ
  have r := h.germ.continuousAt
  have j : Q w 0*deriv (deriv (G w)) 0=P w 0-2*G w 0+2*G w 0^2+
      deriv (G w) 0*((w 0).2.1-(w 0).1.2.2.1) := by
    apply at_zero (f:=fun t => Q w t*deriv (deriv (G w)) t)
      (g:=fun t => P w t-2*G w t+2*G w t^2+deriv (G w) t*((w t).2.1-(w t).1.2.2.1))
      (q.continuousAt.mul g.deriv.deriv.continuousAt)
      (by have := g.continuousAt; have := p.continuousAt; have := g.deriv.continuousAt; fun_prop)
    filter_upwards [Ioo_mem_nhdsGT h.time] with t i
    obtain ⟨a,b,_⟩ := jet_flow (h.near i)
    have k := (h.flow t ⟨i.1,i.2.le⟩).1.2.2
    rw [a,b,B,Q,G,P,mul_div_cancel₀ _ k.ne']
  simp only [G,P,Q,h.start,axis] at j
  linarith

theorem axis_b (h : Launch a w x) :
    deriv (deriv (G w)) 0=gap a/denom a := by
  obtain ⟨g,p,q⟩ := position h.germ
  have r := h.germ.continuousAt
  have pg : 0<G w 0 := by simp [G,h.start,axis,h.pos.1]
  have j : Q w 0*deriv (deriv (deriv (G w))) 0=deriv (P w) 0 +
      deriv (G w) 0*(P w 0/G w 0-2)+deriv (deriv (G w)) 0*((w 0).2.1-2*(w 0).1.2.2.1) := by
    apply at_zero (f:=fun t => Q w t*deriv (deriv (deriv (G w))) t)
      (g:=fun t => deriv (P w) t + deriv (G w) t*(P w t/G w t-2)+
        deriv (deriv (G w)) t*((w t).2.1-2*(w t).1.2.2.1))
      (q.continuousAt.mul g.deriv.deriv.deriv.continuousAt) (by
        have := g.continuousAt
        have := p.continuousAt
        have := g.deriv.continuousAt
        have := g.deriv.deriv.continuousAt
        have := p.deriv.continuousAt
        fun_prop (disch := exact pg.ne'))
    filter_upwards [Ioo_mem_nhdsGT h.time] with t i
    obtain ⟨a,b,c⟩ := jet_flow (h.near i)
    have d := h.flow t ⟨i.1,i.2.le⟩
    have k := (d₁ (d₂ (d₁ d.2))).deriv
    obtain ⟨g,_,q⟩ := d.1
    rw [a,b,c,W,Q,G,P]
    simp only [vector] at k
    unfold P
    rw [k]
    field_simp
  change (w 0).1.2.2.2*deriv (deriv (deriv (G w))) 0=deriv (P w) 0+
    deriv (G w) 0*((w 0).1.2.1/(w 0).1.1-2)+
    deriv (deriv (G w)) 0*((w 0).2.1-2*(w 0).1.2.2.1) at j
  rw [h.start] at j
  simp only [axis,zero_mul,zero_sub,mul_neg] at j
  have k := axis_p h
  have i := axis_a h
  obtain ⟨g₀,p₀,s₀⟩ := h.pos
  rw [eq_div_iff (denom_pos h.pos).ne']
  unfold gap denom Nodal.kerr
  linear_combination (norm := (field_simp; ring))
    a.1*a.2.1*a.2.2.1*j + a.1*a.2.1*k + a.1*a.2.1*(a.2.1/a.1-2)*i

#print axioms axis_p
#print axioms axis_a
#print axioms axis_b
end PC3461.Bifurcation
end
