import OrderSimple

/- Compare zero locations on a fixed unit interval. Clipping is used only
to give the family a continuous representative outside the interval.
Inside it the family has ambient analytic extensions with simple zeros. -/
open Set Metric Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 500000
noncomputable section
namespace PC3461.Nodal
open AdSResponse AdSSection Match Negative
attribute [local fun_prop] analyticAt_fst analyticAt_snd AnalyticAt.prod

def clip (x : ℝ) := max 0 (min x 1)
def point (p : Sample) : Sample := (clip p.1 * extent p.2,p.2)
def value (u : Root) (x : ℝ) := jet 3 u (clip x * extent u)
def zeros (u : Root) := {t ∈ Ioo (0:ℝ) 1 | value u t=0}

theorem clip_eq {t : ℝ} (h : t ∈ Icc (0:ℝ) 1) : clip t=t :=
  by rw [clip,min_eq_left h.2,max_eq_right h.1]

theorem point_mem (p : Sample) : (point p).1 ∈ segment (point p).2 := by
  have h := (pos p.2).le
  have b : 0≤clip p.1 := le_max_left _ _
  have m : clip p.1≤1 := max_le zero_le_one (min_le_right _ _)
  exact ⟨mul_nonneg b h,mul_le_of_le_one_left h m⟩

theorem point_cont : Continuous point := by
  have h := continuous_extent
  unfold point clip
  fun_prop

theorem value_cont : Continuous (fun p : Sample => value p.2 p.1) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  obtain ⟨H,b,e⟩ := jet_family _ (point_mem p) 3
  have c := (ambient_cont.comp point_cont).continuousAt (x:=p)
  apply (b.continuousAt.comp (f:=ambient ∘ point) (x:=p) c).congr_of_eventuallyEq
  filter_upwards [point_cont.continuousAt.eventually e] with y hy
  exact hy (point_mem y)

variable {u : Root} {t : ℝ}

theorem scaled_interior (u : Root) (h : t ∈ Ioo (0:ℝ) 1) :
    t*extent u ∈ Ioo 0 (extent u) :=
  ⟨mul_pos h.1 (pos u),mul_lt_of_lt_one_left (pos u) h.2⟩

theorem endpoint (h : nonlinear u) (i : t ∈ Icc (0:ℝ) 1) (z : value u t=0) : t ∈ zeros u := by
  refine ⟨⟨?_,?_⟩,z⟩
  · rcases i.1.eq_or_lt with rfl|l
    · simp only [value,clip_eq i,zero_mul] at z
      exact False.elim ((axes h).1 z)
    exact l
  rcases i.2.eq_or_lt with rfl|r
  · simp only [value,clip_eq i,one_mul] at z
    exact False.elim ((axes h).2 z)
  exact r

theorem nonzero_derivative (h : nonlinear u) (z : t ∈ zeros u) : deriv (value u) t ≠ 0 := by
  have i := scaled_interior u z.1
  have q : jet 3 u (t*extent u)=0 := by simpa only [value,clip_eq (Ioo_subset_Icc_self z.1)] using z.2
  have m := simple h i q
  have d := (jet_d u 3 i).comp t ((hasDerivAt_id' t).mul_const (extent u))
  have v : value u =ᶠ[𝓝 t] (fun x => jet 3 u (x*extent u)) := by
    filter_upwards [isOpen_Ioo.mem_nhds z.1] with x hx
    rw [value,clip_eq (Ioo_subset_Icc_self hx)]
  exact (d.congr_of_eventuallyEq v).deriv.trans_ne
    (mul_ne_zero m (mul_ne_zero one_ne_zero (pos u).ne'))

theorem value_analytic (u : Root) (i : t ∈ Ioo (0:ℝ) 1) :
    ∃ F : Frame → ℝ, AnalyticAt ℝ F (t,u.val) ∧
      ∀ᶠ p : Sample in 𝓝 (t,u), value p.2 p.1=F (ambient p) := by
  obtain ⟨l,_,a,_,j⟩ := ends u
  let T : Frame → Frame := fun z => (z.1*l z.2,z.2)
  have b : AnalyticAt ℝ T (t,u.val) := by unfold T; fun_prop
  obtain ⟨H,v,e⟩ := jet_family _ (point_mem (t,u)) 3
  have m : T (t,u.val)=ambient (point (t,u)) := by
    simp only [point,ambient,T,j.self_of_nhds.1,clip_eq (Ioo_subset_Icc_self i)]
  have v' : AnalyticAt ℝ H (T (t,u.val)) := m.symm ▸ v
  have c : ContinuousAt (@Prod.fst ℝ Root) (t,u) := continuous_fst.continuousAt
  have d : ContinuousAt (@Prod.snd ℝ Root) (t,u) := continuous_snd.continuousAt
  refine ⟨H ∘ T,v'.comp b,?_⟩
  filter_upwards [point_cont.continuousAt.eventually e,c.eventually (isOpen_Ioo.eventually_mem i),
    d.eventually j] with q y w k
  refine (y (point_mem q)).trans ?_
  simp only [Function.comp_apply,point,ambient,T,k.1,clip_eq (Ioo_subset_Icc_self w)]

#print axioms value_cont
#print axioms nonzero_derivative
#print axioms value_analytic
end PC3461.Nodal
end
