import BifurcationHalf

/- Normalization of a launch on the affine sheet with arbitrary
inward slope. A regular shot cannot run beyond the opposite axis. -/
open Set Metric Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 250000
noncomputable section
namespace PC3461.Bifurcation
open AdSResponse AdSSection Match Negative
attribute [local fun_prop] analyticAt_fst analyticAt_snd AnalyticAt.prod

def triple (a : Data) : Triple := (a.1,a.2.1,a.2.2.2)
def affine (a : Data) := triple a ∈ roots ∧ gap a=0
def projected (a : Data) : Data := (a.1,a.2.1,a.2.2.1,Nodal.kerr a.1 a.2.1)
def project (z : Input) := (z.1,projected z.2)

theorem projected_zero (a : Data) : gap (projected a)=0 := sub_self _

theorem project_analytic (z : Input) : AnalyticAt ℝ project z := by
  unfold project projected Nodal.kerr
  fun_prop

variable {a : Data} {x : ℝ}

theorem affine.fixed (h : affine a) : projected a=a := by
  have g : a.2.2.2=Nodal.kerr a.1 a.2.1 := sub_eq_zero.mp h.2
  simp only [projected,← g]

theorem affine.near (h : affine a) : ∀ᶠ b in 𝓝 a, affine (projected b) := by
  let u : Root := ⟨_,h.1⟩
  have i : ¬Nodal.nonlinear u := fun g => g (sub_eq_zero.mp h.2)
  have c : Continuous triple := by unfold triple; fun_prop
  filter_upwards [(c.tendsto a).eventually (Nodal.kerr_open i)] with b e
  exact ⟨e,projected_zero b⟩

theorem affine.interval (h : affine a) (p : positive a) :
    ∃ (r : ℝ) (g v q : ℝ → ℝ) (s : ℝ),
      System (-1) 1 a.2.2.2 0 r g v q ∧ g 0=a.1 ∧ v 0=a.2.1 ∧
      derivWithin q (Icc 0 r) 0=a.2.2.1 ∧ EqOn g (fun t => a.1+s*t) (Icc 0 r) := by
  let u : Root := ⟨_,h.1⟩
  have i : ¬Nodal.nonlinear u := fun g => g (sub_eq_zero.mp h.2)
  obtain ⟨d,l⟩ := NegativeNormalization.rebase (Nodal.prof u).sys p.2.2
  let j := Nodal.prof u
  refine ⟨_,_,_,_,(a.2.1-2*a.1*(1-a.1))/a.2.2.1,d,?_,?_,?_,?_⟩
  · simp only [zero_div,add_zero]; exact j.first
  · simp only [zero_div,add_zero]; exact j.second
  · rw [l,(Nodal.prof u).slope,mul_one]
  intro t m
  have s : t/a.2.2.1 ∈ Nodal.segment u := by
    refine ⟨div_nonneg m.1 p.2.2.le,(div_le_iff₀ p.2.2).mpr ?_⟩
    rw [mul_comm]
    simpa only [sub_zero] using! m.2
  simp only [zero_add]
  change Nodal.warp u (t/a.2.2.1)=_
  rw [Sturm.affine i s]
  simp only [u,triple]
  ring

theorem affine.zero (h : affine a) (r : Ready a x) : raw a x=0 := by
  rcases r with ⟨rfl,p⟩|⟨w,p⟩
  · rw [raw_axis p,h.2,zero_div]
  obtain ⟨b,g,v,q,s,d,l,m,j,f⟩ := h.interval p.pos
  have t : x<b := by
    by_contra! c
    have e : EqOn (Q w) q (Ioo 0 b) := by
      intro y i
      have k := (original (a:=a) d l m rfl j i).2
      rw [(p.shrink i.1 (i.2.le.trans c)).shot] at k
      exact congrArg (fun z => z.1.2.2.2) k
    have a₀ := e.of_subset_closure
      (show ContinuousOn (Q w) (Icc 0 b) from
        continuous_snd.comp_continuousOn (continuous_snd.comp_continuousOn
          (continuous_snd.comp_continuousOn (continuous_fst.comp_continuousOn
            (p.limit.mono (Icc_subset_Icc le_rfl c))))))
      d.cq.continuousOn Ioo_subset_Icc_self (by rw [closure_Ioo d.ordered.ne])
    exact (p.flow _ ⟨d.ordered,c⟩).1.2.2.ne'
      ((a₀ (right_mem_Icc.mpr d.ordered.le)).trans d.qb)
  have e : Nodal.atStart a =ᶠ[𝓝 x] fun y => a.1+s*y := by
    filter_upwards [Ioo_mem_nhds p.time t] with y i
    rw [Nodal.atStart,ite_eq_right i.1.ne',(original (a:=a) d l m rfl j i).2]
    exact f (Ioo_subset_Icc_self i)
  rw [double (l:=fun y => a.1+s*y) p.time.le (by fun_prop) (e.filter_mono nhdsWithin_le_nhds)]
  have z : deriv (fun y => a.1+s*y)=(fun _ => s) := by
    funext y
    simpa only [mul_one] using (((hasDerivAt_id' y).const_mul s).const_add a.1).deriv
  rw [z]
  exact (hasDerivAt_const _ _).deriv

#print axioms affine.near
#print axioms affine.zero
end PC3461.Bifurcation
end
