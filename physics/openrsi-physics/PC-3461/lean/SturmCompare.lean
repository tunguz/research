import BifurcationLocal

/- Scalar Sturm comparison with no regularity required of either
potential at the boundary. The first mode and its derivative vanish
at both ends. The comparison solution need only have continuous
traces there. -/
open Set Metric Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 250000
noncomputable section
namespace PC3461.Bifurcation
open AdSResponse AdSSection Match Negative
attribute [local fun_prop] analyticAt_fst analyticAt_snd AnalyticAt.prod

structure Equation (V f j : ℝ → ℝ) : Prop where
  c : ContinuousOn f Global.I
  d : ContinuousOn j Global.I
  first : ∀ x ∈ Global.J, HasDerivAt f (j x) x
  second : ∀ x ∈ Global.J, HasDerivAt j (-V x*f x) x

structure Dirichlet (V f j : ℝ → ℝ) : Prop extends Equation V f j where
  left : f (-1)=0 ∧ j (-1)=0
  right : f 1=0 ∧ j 1=0
  fin : (nodes f).Finite

variable {V U f g j k : ℝ → ℝ} {x y s : ℝ}

theorem orient (h : x<y) (c : ContinuousOn f (Ioo x y)) (z : ∀ v ∈ Ioo x y, f v ≠ 0) :
    ∃ a : ℝ, ∀ v ∈ Ioo x y, 0<a*f v := by
  obtain ⟨w,i⟩ := nonempty_Ioo.mpr h
  refine ⟨f w,?_⟩
  intro v l
  by_contra! e
  have a := (continuousOn_const (c:=f w)).mul c
  obtain ⟨b,o,t⟩ := isPreconnected_Ioo.intermediate_value₂ l i a
    (continuousOn_const (c:=(0:ℝ))) e (mul_self_nonneg (f w))
  exact mul_ne_zero (z w i) (z b o) t

private theorem side_pos (h : x<y) (v : f x=0) (d : HasDerivAt f s x)
    (p : ∀ z ∈ Ioo x y, 0<f z) : 0 ≤ s := by
  apply ge_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp d).2
  filter_upwards [Ioo_mem_nhdsGT h] with z i
  rw [slope_def_field,v,sub_zero]
  exact div_nonneg (p z i).le (sub_pos.mpr i.1).le

private theorem side_neg (h : x<y) (v : f y=0) (d : HasDerivAt f s y)
    (p : ∀ z ∈ Ioo x y, 0<f z) : s≤0 := by
  apply le_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp d).1
  filter_upwards [Ioo_mem_nhdsLT h] with z i
  rw [slope_def_field,v,sub_zero]
  exact div_nonpos_of_nonneg_of_nonpos (p z i).le (sub_neg.mpr i.2).le

theorem Dirichlet.between (a : Dirichlet V f j) (b : Equation U g k)
    (p : ∀ x ∈ Global.J, V x<U x) (h : x<y) (l : -1≤x) (r : y≤1)
    (v : f x=0) (w : f y=0) (z : ∀ u ∈ Ioo x y, f u≠0) :
    ∃ u ∈ nodes g, x<u ∧ u<y := by
  have m : Ioo x y ⊆ Global.J := Ioo_subset_Ioo l r
  have t : Icc x y ⊆ Global.I := Icc_subset_Icc l r
  by_contra! e
  have o : ∀ u ∈ Ioo x y, g u≠0 :=
    fun u i d => i.2.not_ge (e u ⟨m i,d⟩ i.1)
  obtain ⟨s,q⟩ := orient h ((a.c.mul b.c).mono (Ioo_subset_Icc_self.trans t))
    (fun u i => mul_ne_zero (z u i) (o u i))
  let H := fun u => s*(j u*g u-f u*k u)
  have c : ContinuousOn H (Icc x y) := (continuousOn_const.mul
    ((a.d.mul b.c).sub (a.c.mul b.d))).mono t
  have d (u : ℝ) (i : u ∈ Ioo x y) :
      HasDerivAt H ((U u-V u)*(s*(f u*g u))) u := by
    refine ((((a.second u (m i)).fun_mul (b.first u (m i))).fun_sub
      ((a.first u (m i)).fun_mul (b.second u (m i)))).const_mul s).congr_deriv ?_
    ring
  have k' : StrictMonoOn H (Icc x y) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) c
    rw [interior_Icc]
    intro u i
    rw [(d u i).deriv]
    exact mul_pos (sub_pos.mpr (p u (m i))) (q u i)
  have hl : 0≤H x := by
    rcases l.eq_or_lt with l'|l'
    · simp [H,← l',a.left]
    have t' : x ∈ Global.J := ⟨l',h.trans_le r⟩
    apply side_pos h (show s*(f x*g x)=0 by rw [v,zero_mul,mul_zero]) _ q
    exact (((a.first _ t').fun_mul (b.first _ t')).const_mul s).congr_deriv
      (by simp [H,v])
  have hr : H y≤0 := by
    rcases r.eq_or_lt with r'|r'
    · simp [H,r',a.right]
    have t' : y ∈ Global.J := ⟨l.trans_lt h,r'⟩
    apply side_neg h (show s*(f y*g y)=0 by rw [w,zero_mul,mul_zero]) _ q
    exact (((a.first _ t').fun_mul (b.first _ t')).const_mul s).congr_deriv
      (by simp [H,w])
  exact (k' (left_mem_Icc.mpr h.le) (right_mem_Icc.mpr h.le) h).not_ge (hr.trans hl)

theorem Dirichlet.compare (a : Dirichlet V f j) (b : Equation U g k)
    (p : ∀ x ∈ Global.J, V x<U x) (fin : (nodes g).Finite) :
    (nodes f).ncard<(nodes g).ncard := by
  let S := insert (-1:ℝ) (insert (1:ℝ) (nodes f))
  have c : S.Finite := (a.fin.insert _).insert _
  have m : ∀ u ∈ S, u ∈ Global.I ∧ f u=0 := by
    intro u i
    rcases i with e|e|e
    · rw [e]
      exact ⟨by unfold Global.I; norm_num,a.left.1⟩
    · rw [e]
      exact ⟨by unfold Global.I; norm_num,a.right.1⟩
    exact ⟨Ioo_subset_Icc_self e.1,e.2⟩
  have l : S.ncard≤(nodes g).ncard+1 := by
    rw [Set.ncard_eq_toFinset_card _ c,Set.ncard_eq_toFinset_card _ fin]
    apply Finset.card_le_of_interleaved
    intro x i y o h r
    obtain ⟨u,v⟩ := m x (c.mem_toFinset.mp i)
    obtain ⟨w,q⟩ := m y (c.mem_toFinset.mp o)
    obtain ⟨z,d,e⟩ := a.between b p h u.1 w.2 v q (by
      intro z l' n
      have z' : z ∈ nodes f := ⟨Ioo_subset_Ioo u.1 w.2 l',n⟩
      exact r z (c.mem_toFinset.mpr (Or.inr (Or.inr z'))) l')
    exact ⟨z,fin.mem_toFinset.mpr d,e⟩
  unfold S at l
  rw [ncard_insert_of_notMem (by norm_num [nodes,Global.J]) (a.fin.insert _),
    ncard_insert_of_notMem (by norm_num [nodes,Global.J]) a.fin] at l
  omega

#print axioms Dirichlet.compare
end PC3461.Bifurcation
end
