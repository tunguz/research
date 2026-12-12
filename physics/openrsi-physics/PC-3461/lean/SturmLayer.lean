import BifurcationFixed

/- At every fixed admissible angular constant the affine family is
an analytic graph over the entire open interval of tilts. -/
open Set Metric Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 250000
noncomputable section
namespace PC3461.Bifurcation
open AdSResponse AdSSection Match Negative
attribute [local fun_prop] analyticAt_fst analyticAt_snd AnalyticAt.prod

variable {n : ℕ} {K b t : ℝ}

theorem Region.factors (h : Region b t) :
    0<gain₁ b ∧ 0<gain₂ b ∧ 0<1-(gain₁ b*t)^2 ∧ 0<1-(gain₂ b*t)^2 := by
  rcases lt_trichotomy 0 t with p|rfl|p
  · exact h.gains p
  · have u := h.pos
    have v := sub_pos.mpr h.unit
    simp only [gain₁,gain₂,mul_zero]
    exact ⟨by positivity,by positivity,by norm_num,by norm_num⟩
  simpa only [mul_neg,neg_sq] using h.symmetric.gains (neg_pos.mpr p)

theorem Region.spin_d (h : Region b t) : deriv (fun x => spin x t) b<0 := by
  have p := h.pos
  have d := (hasDerivAt_id' b).const_sub 1
  have k := (peak_d _).comp b (d.div_const 3)
  have a := (gain₁_d h.unit).mul_const t
  have c := (gain₂_d p).mul_const t
  have f := (k.fun_mul ((a.fun_pow 2).const_sub 1)).fun_mul ((c.fun_pow 2).const_sub 1)
  have e : (fun x => spin x t) =ᶠ[𝓝 b] (fun x => peak (mid x)*
      (1-(gain₁ x*t)^2)*(1-(gain₂ x*t)^2)) := by
    have u : Tendsto (fun x : ℝ => (x,t)) (𝓝 b) (𝓝 (b,t)) :=
      (show Continuous (fun x : ℝ => (x,t)) by fun_prop).tendsto _
    filter_upwards [u.eventually h.near] with x o
    exact o.product
  have q : 0 < mid b := (abs_nonneg _).trans_lt h.width
  have r : mid b<1/3 := by unfold mid; linarith
  have r₁ : 0<1-mid b := by linarith
  have r₂ : 0<1-2*mid b := by linarith
  have r₃ : 0<1-3*mid b := by linarith
  have r₄ : 0<3-4*mid b := by linarith
  have hp : 0<peak (mid b) := by unfold peak; positivity
  have h₁ := sub_pos.mpr h.unit
  obtain ⟨s,w,y,z⟩ := h.factors
  have helper (u w : ℝ) (pu : 0<u) (pw : 0<w) : 0≤(2:ℝ)*(u*t)*(w*t) := by
    rw [show 2*(u*t)*(w*t)=2*u*w*t^2 by ring]
    positivity
  rw [(f.congr_of_eventuallyEq e).deriv]
  simp only [Function.comp_apply,show (2:ℕ)-1=1 by decide,pow_one,
    ← show mid b=(1-b)/3 from rfl]
  apply add_neg_of_neg_of_nonpos
  · apply mul_neg_of_neg_of_pos _ z
    apply add_neg_of_neg_of_nonpos
    · apply mul_neg_of_neg_of_pos _ y
      exact mul_neg_of_pos_of_neg (by positivity) (by norm_num)
    apply mul_nonpos_of_nonneg_of_nonpos hp.le
    apply neg_nonpos.mpr
    exact helper _ _ s (by positivity)
  apply mul_nonpos_of_nonneg_of_nonpos (mul_pos hp y).le
  apply neg_nonpos.mpr
  exact helper _ _ w (by positivity)

theorem spin_decreasing (v : |t|<1) :
    StrictAntiOn (fun x => spin x t) (Ioo 0 (edge |t|)) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioo _ _) (by
    unfold spin Nodal.kerr nearP nearG mid
    fun_prop)
  rw [isOpen_Ioo.interior_eq]
  exact fun _ h => (Region.iff_edge.mpr ⟨h.1,v,h.2⟩).spin_d

theorem spin_unique (p : 0<K) (q : K<32/729) (v : |t|<1) :
    ∃! b, Region b t ∧ spin b t=K := by
  have e : spin (edge |t|) t=0 := by
    rcases lt_trichotomy 0 t with l|rfl|l
    · rw [abs_of_pos l,spin_edge l]
    · norm_num [edge,spin,Nodal.kerr,nearP,nearG,mid]
    rw [abs_of_neg l,← spin_neg _ t,spin_edge (neg_pos.mpr l)]
  have c : Continuous (fun x => spin x t) := by unfold spin Nodal.kerr nearP nearG mid; fun_prop
  have a : spin 0 t=32/729 := by unfold spin Nodal.kerr nearP nearG mid; ring
  obtain ⟨x,l,k⟩ := intermediate_value_Ioo' (edge_pos (abs_nonneg t)).le c.continuousOn
    (show K ∈ Ioo (spin (edge |t|) t) (spin 0 t) from ⟨e.trans_lt p,q.trans_eq a.symm⟩)
  refine ⟨x,⟨Region.iff_edge.mpr ⟨l.1,v,l.2⟩,k⟩,?_⟩
  rintro y ⟨h,d⟩
  exact (spin_decreasing v).injOn ⟨h.pos,(Region.iff_edge.mp h).2.2⟩ l (d.trans k.symm)

def layer (K t : ℝ) := if i : 0<K ∧ K<32/729 ∧ |t|<1 then
    (spin_unique i.1 i.2.1 i.2.2).exists.choose else 0

theorem layer_mem (p : 0<K) (q : K<32/729) (v : |t|<1) :
    Region (layer K t) t ∧ spin (layer K t) t=K := by
  rw [layer,dite_eq_left (show 0<K ∧ K<32/729 ∧ |t|<1 from ⟨p,q,v⟩)]
  exact (spin_unique p q v).exists.choose_spec

theorem layer_analytic (p : 0<K) (q : K<32/729) (v : |t|<1) :
    AnalyticAt ℝ (layer K) t := by
  obtain ⟨h,i⟩ := layer_mem p q v
  let F := fun x : Nodal.Frame => spin x.1 x.2.1-K
  have a : AnalyticAt ℝ F (layer K t,t,0,0) := by
    unfold F spin Nodal.kerr nearP nearG mid
    fun_prop
  have c : deriv (fun x => F (x,t,0,0)) (layer K t)≠0 := by
    have d : DifferentiableAt ℝ (fun x => spin x t) (layer K t) := by
      unfold spin Nodal.kerr nearP nearG mid
      fun_prop
    exact (d.hasDerivAt.sub_const K).deriv.trans_ne h.spin_d.ne
  obtain ⟨g,j,l,k⟩ := Nodal.shifted a (sub_eq_zero.mpr i) c
  let V := fun y : ℝ => (y,(0:ℝ),(0:ℝ))
  have u : AnalyticAt ℝ (g ∘ V) t := j.comp (f:=V) (by unfold V; fun_prop)
  apply u.congr
  have w := u.continuousAt.tendsto
  change Tendsto _ _ (𝓝 (g (t,0,0))) at w
  rw [l] at w
  have r := w.prodMk_nhds (show Tendsto V (𝓝 t) (𝓝 (t,0,0)) from
    (show Continuous V by unfold V; fun_prop).tendsto t)
  have y := w.prodMk_nhds (show Tendsto (fun y => y) (𝓝 t) (𝓝 t) from tendsto_id)
  filter_upwards [r.eventually k,y.eventually h.near] with x o b'
  exact (spin_unique p q b'.small).unique ⟨b',sub_eq_zero.mp (o.mpr rfl)⟩ (layer_mem p q b'.small)

#print axioms Region.spin_d
#print axioms spin_unique
#print axioms layer_analytic
end PC3461.Bifurcation
end
