import OrderLimitSimple

/- Local zero charts in the relative volume coordinate, valid across
the Kerr axis data as well as at non-affine solutions. -/
open Set Metric Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 500000
noncomputable section
namespace PC3461.Nodal
open AdSResponse AdSSection Match Negative
attribute [local fun_prop] analyticAt_fst analyticAt_snd AnalyticAt.prod


namespace Oscillation

def sample (u : Root) (t : ℝ) := weighted u (t*extent u)
def positions (u : Root) := {t ∈ Ioo (0:ℝ) 1 | sample u t=0}

variable {u : Root} {t : ℝ}

theorem off_axis (b : u ∈ regularClosure) (i : t ∈ Icc (0:ℝ) 1)
    (z : sample u t=0) : t ∈ positions u := by
  refine ⟨⟨?_,?_⟩,z⟩
  · rcases i.1.eq_or_lt with rfl|l
    · simp only [sample,zero_mul] at z
      exact False.elim ((limit_ends b).1 z)
    exact l
  rcases i.2.eq_or_lt with rfl|r
  · simp only [sample,one_mul] at z
    exact False.elim ((limit_ends b).2 z)
  exact r

theorem lift (u : Root) (i : t ∈ Icc (0:ℝ) 1) :
    ∃ F : Frame → ℝ, AnalyticAt ℝ F (t,u.val) ∧
      ∀ᶠ p : Sample in 𝓝 (t,u), p.2 ∈ regularClosure → p.1 ∈ Icc (0:ℝ) 1 →
        sample p.2 p.1=F (ambient p) := by
  obtain ⟨l,_,a,_,j⟩ := ends u
  let m : Frame → Frame := fun z => (z.1*l z.2,z.2)
  have d : AnalyticAt ℝ m (t,u.val) := by unfold m; fun_prop
  obtain ⟨H,b,f⟩ := extends_weighted _ ((unit (p:=(t,u))).mpr i)
  have k : m (t,u.val)=ambient (scale (t,u)) := by simp only [m,scale,ambient,j.self_of_nhds.1]
  have y : AnalyticAt ℝ H (m (t,u.val)) := k.symm ▸ b
  refine ⟨H ∘ m,y.comp d,?_⟩
  filter_upwards [(scale_cont.tendsto (t,u)).eventually f,
    (continuous_snd.tendsto (t,u)).eventually j] with p v l' b' w
  exact (v (unit.mpr w) b').trans (by simp only [m,Function.comp_apply,scale,ambient,l'.1])

theorem crossing (b : u ∈ regularClosure) (z : t ∈ positions u) :
    ∃ g : Triple → ℝ, AnalyticAt ℝ g u.val ∧ g u.val=t ∧
      ∀ᶠ p : Sample in 𝓝 (t,u), p.2 ∈ regularClosure →
        (p.1 ∈ positions p.2 ↔ p.1=g p.2.val) := by
  obtain ⟨F,a,e⟩ := lift u (Ioo_subset_Icc_self z.1)
  have h : F (t,u.val)=0 := (e.self_of_nhds b (Ioo_subset_Icc_self z.1)).symm.trans z.2
  have l : Tendsto (fun y => (y,u)) (𝓝 t) (𝓝 (t,u)) := tendsto_id.prodMk_nhds tendsto_const_nhds
  have k : sample u =ᶠ[𝓝 t] (fun y => F (y,u.val)) := by
    filter_upwards [l.eventually e,isOpen_Ioo.mem_nhds z.1] with y v i
    exact v b (Ioo_subset_Icc_self i)
  have j := scaled_interior u z.1
  have d := ((extends_weighted _ (Ioo_subset_Icc_self j)).slice b j).differentiableAt.hasDerivAt
  have d' : deriv (sample u) t≠0 :=
    (d.comp t ((hasDerivAt_id' t).mul_const (extent u))).deriv.trans_ne
      (mul_ne_zero (simple b j z.2) (mul_ne_zero one_ne_zero (pos u).ne'))
  obtain ⟨g,r,i,q⟩ := shifted a h (k.deriv_eq.symm.trans_ne d')
  refine ⟨g,r,i,?_⟩
  have m : ContinuousAt (@Prod.fst ℝ Root) (t,u) := continuous_fst.continuousAt
  filter_upwards [e,m.eventually (isOpen_Ioo.eventually_mem z.1),
    (ambient_cont.continuousAt (x:=(t,u))).eventually q] with p ep jp cp v
  change (p.1∈Ioo (0:ℝ) 1 ∧ sample p.2 p.1=0) ↔ _
  rw [and_iff_right jp,ep v (Ioo_subset_Icc_self jp),cp]
  rfl

theorem branch (b : u ∈ regularClosure) (t : ℝ) :
    ∃ g : Triple → ℝ, AnalyticAt ℝ g u.val ∧ g u.val=t ∧
      ∀ᶠ p : Sample in 𝓝 (t,u), p.2 ∈ regularClosure →
        (p.1 ∈ positions p.2 ↔ t∈positions u ∧ p.1=g p.2.val) := by
  by_cases z : t∈positions u
  · obtain ⟨g,d,i,e⟩ := crossing b z
    exact ⟨g,d,i,e.mono fun _ q v => (q v).trans (and_iff_right z).symm⟩
  refine ⟨fun _ => t,analyticAt_const,rfl,?_⟩
  by_cases m : t ∈ Icc (0:ℝ) 1
  · obtain ⟨F,a,e⟩ := lift u m
    have k : F (t,u.val) ≠ 0 := fun h => z (off_axis b m ((e.self_of_nhds b m).trans h))
    filter_upwards [e,(ambient_cont.tendsto (t,u)).eventually
      (a.continuousAt.eventually (isOpen_ne.eventually_mem k))] with p eq l v
    exact iff_of_false (fun i => l ((eq v (Ioo_subset_Icc_self i.1)).symm.trans i.2)) (fun i => z i.1)
  have c : ContinuousAt (@Prod.fst ℝ Root) (t,u) := continuous_fst.continuousAt
  filter_upwards [c.eventually (isClosed_Icc.isOpen_compl.eventually_mem
    (show t ∈ (Icc (0:ℝ) 1)ᶜ from m))] with p l _
  exact iff_of_false (fun i => l (Ioo_subset_Icc_self i.1)) (fun i => z i.1)

#print axioms crossing
#print axioms branch
end Oscillation
end PC3461.Nodal
end
