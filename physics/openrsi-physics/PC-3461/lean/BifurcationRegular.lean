import BifurcationFactor

/- A smooth resonant mode in the original volume coordinate gives a
two-sided regular solution of the normalized equation. The coordinate
change preserves the full nodal count. -/
open Set Metric Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 250000
noncomputable section
namespace PC3461.Bifurcation
open AdSResponse AdSSection Match Negative
attribute [local fun_prop] analyticAt_fst analyticAt_snd AnalyticAt.prod
open scoped ContDiff

structure Regular (b t : ℝ) (f j : ℝ → ℝ) : Prop extends Pair b t f j where
  c : ContinuousOn f Global.I
  d : ContinuousOn j Global.I
  left : j (-1)=0
  right : j 1=0
  simple : ∀ x ∈ Global.J, f x=0 → j x≠0

def nodes (f : ℝ → ℝ) := {x ∈ Global.J | f x=0}

variable {b t x : ℝ} {u : Root} {n : ℕ}

theorem Region.model (h : Region b t) (v : u.val=param b t 0) :
    Nodal.extent u=full b t 1 ∧
      EqOn (Nodal.warp u) (modelG b t 1) (Nodal.segment u) ∧
      EqOn (Nodal.area u) (modelQ b t 1) (Nodal.segment u) := by
  obtain ⟨g,p,s⟩ := model_start h zero_lt_one
  have l : u.val.2.2=spin b t := by rw [v]; exact add_zero _
  exact Nodal.represents (l.symm ▸ affine_system h zero_lt_one) (by rw [v]; exact g)
    (by rw [v]; exact p) s

theorem Region.normalized (h : Region b t) (v : u.val=param b t 0) (r : Nodal.Resonant u n) :
    ∃ f j : ℝ → ℝ, Regular b t f j ∧ ContDiffOn ℝ ∞ f Global.I ∧ (nodes f).Finite ∧ (nodes f).ncard=n := by
  obtain ⟨W,s,_,_,d,z,fin,count⟩ := r
  obtain ⟨l,g,q⟩ := h.model v
  let a := scale b t 1
  let y := coordinate b t 1
  let f := fun x => W (y x)
  let j := fun x => shape t x^4 * (derivWithin W (Nodal.segment u) (y x)*a)
  have p := h.scale_pos zero_lt_one
  have interior_y (x : ℝ) (i : x ∈ Global.J) : y x ∈ Ioo 0 (Nodal.extent u) := by
    rw [l]
    exact interior h zero_lt_one i
  have m : MapsTo y Global.I (Nodal.segment u) := by
    intro x i
    change y x ∈ Icc 0 (Nodal.extent u)
    rw [l]
    exact ⟨mul_nonneg p.le (by linarith [i.1]),mul_le_mul_of_nonneg_left
      (by linarith [i.2]) p.le⟩
  have a' : ContinuousOn y Global.I := by unfold y coordinate; fun_prop
  have m' (x : ℝ) (i : x ∈ Global.J) : Nodal.segment u ∈ 𝓝 (y x) :=
    Icc_mem_nhds (interior_y _ i).1 (interior_y _ i).2
  have df (x : ℝ) (i : x ∈ Global.J) :
      HasDerivAt f (deriv W (y x)*a) x :=
    ((s.contDiffAt (m' _ i)).differentiableAt (by simp)).hasDerivAt.comp x (coordinate_d b t 1 x)
  have j' (x : ℝ) (i : x ∈ Global.J) : j x=shape t x^4 * (deriv W (y x)*a) := by
    unfold j; rw [derivWithin_of_mem_nhds (m' _ i)]
  have dj (x : ℝ) (i : x ∈ Global.J) :
      HasDerivAt j (weight b t x*shape t x^3*f x) x := by
    have l' := ((d _ (interior_y _ i)).comp x (coordinate_d b t 1 x)).div_const
      (scale b t 1 ^ 7*b^4)
    refine (l'.congr_deriv ?_).congr_of_eventuallyEq ?_
    · rw [g (m (Ioo_subset_Icc_self i)),q (m (Ioo_subset_Icc_self i))]
      unfold weight modelG modelQ f y
      rw [inverse_coord h zero_lt_one,area]
      field_simp [p.ne',h.pos.ne']
    filter_upwards [isOpen_Ioo.mem_nhds i] with w k
    rw [j' _ k]
    change _=(Nodal.area u (y w)^4 *deriv W (y w))/(scale b t 1 ^7*b^4)
    rw [q (m (Ioo_subset_Icc_self k)),modelQ]
    unfold y a
    rw [inverse_coord h zero_lt_one,area]
    field_simp [p.ne',h.pos.ne']
  have flux : Pair b t f j :=
    ⟨fun x i => (df x i).differentiableAt,fun x i => (j' x i).trans
      (congrArg (shape t x ^ 4 * ·) (df x i).deriv.symm),dj⟩
  have cd := (s.derivWithin (uniqueDiffOn_Icc (Nodal.pos u)) (m:=∞) (by simp)).continuousOn
  refine ⟨f,j,⟨flux,s.continuousOn.comp a' m,?_,by simp [j,shape],by simp [j,shape],?_⟩,?_⟩
  · exact (show ContinuousOn (fun x => shape t x ^ 4) Global.I by unfold shape; fun_prop).mul
      ((cd.comp a' m).mul continuousOn_const)
  · intro x i e
    rw [j' x i]
    exact mul_ne_zero (pow_ne_zero _ (h.shape_pos i).ne') (mul_ne_zero
      (z _ (interior_y x i) e) p.ne')
  have bij : BijOn y (nodes f) {w ∈ Ioo 0 (Nodal.extent u) | W w=0} := by
    refine ⟨fun x i => ⟨interior_y _ i.1,i.2⟩,?_,?_⟩
    · intro x _ w _ e
      exact (inverse_coord h zero_lt_one x).symm.trans
        ((congrArg (coord b t 1) e).trans (inverse_coord h zero_lt_one w))
    intro w i
    have k := i.1
    rw [l] at k
    have a₀ := inverse_coordinate h zero_lt_one w
    exact ⟨_,⟨coord_interior h zero_lt_one k,(congrArg W a₀).trans i.2⟩,a₀⟩
  exact ⟨s.comp (show ContDiffOn ℝ ∞ y Global.I by unfold y coordinate; fun_prop) m,
    bij.finite_iff_finite.mpr fin,bij.ncard_eq.trans count⟩

theorem Region.regular (h : Region b t) (v : u.val=param b t 0) (r : Nodal.Resonant u n) :
    ∃ f j : ℝ → ℝ, Regular b t f j ∧ (nodes f).ncard=n := by
  obtain ⟨f,j,a,_,_,l⟩ := h.normalized v r
  exact ⟨f,j,a,l⟩

#print axioms Region.normalized

#print axioms Region.regular
end PC3461.Bifurcation
end
