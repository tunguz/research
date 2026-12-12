import LineCut

/- Each local open interval separates its endpoints by a global real coordinate. -/
open Set Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 1350000
noncomputable section
namespace PC3461.Line
variable {X : Type*} [TopologicalSpace X]

private def clip (x : ℝ) := min 1 (max 0 x)
private theorem clip_val {x : ℝ} (hx : x ∈ Icc 0 1) : clip x = x := by
  rw [clip,max_eq_right hx.1,min_eq_right hx.2]

private theorem clip_bounds (x : ℝ) : clip x ∈ Icc 0 1 :=
  ⟨le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩

private theorem clip_mid {x : ℝ} (h : clip x ∈ Ioo 0 1) : clip x = x := by
  unfold clip at *
  have hx : x ≤ 1 := by
    by_contra! e
    exact h.2.not_ge (le_min le_rfl (e.le.trans (le_max_right _ _)))
  have h0 : 0 ≤ x := by
    by_contra! e
    exact h.1.not_ge (le_trans (min_le_right _ _) (max_le le_rfl e.le))
  rw [max_eq_right h0,min_eq_right hx]

private theorem nonzero {y : ℝ} (hy : y ∈ Ioo 0 1) : (y : UnitAddCircle) ≠ 0 := by
  intro h
  have k : y ∈ Ico 0 (0+(1:ℝ)) := by rw [zero_add]; exact ⟨hy.1.le,hy.2⟩
  have z : (0:ℝ) ∈ Ico 0 (0+(1:ℝ)) := by constructor <;> norm_num
  exact hy.1.ne' ((AddCircle.coe_eq_coe_iff_of_mem_Ico k z).mp (by simpa using h))

variable {f : ℝ → X} {a b : ℝ}
theorem Patch.cut [T2Space X] (p : Patch f a b) (h : Lifts X) :
    ∃ c : Cut X, ∀ t ∈ Icc a b, c.f (f t) = unit a b t := by
  obtain ⟨F,cF,e,z⟩ := p.circle
  obtain ⟨g,cg,eg,ag⟩ := h F cF (f a) (unit a b a) (e a (left_mem_Icc.mpr p.lt.le)).symm
  let A := Icc a b
  have : PreconnectedSpace A := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  let u : A → ℝ := fun x => g (f x)
  let v : A → ℝ := fun x => unit a b x
  have cu : Continuous u := cg.comp (continuousOn_iff_continuous_domRestrict.mp p.cont)
  have cv : Continuous v := (continuous_subtype_val.sub continuous_const).div_const _
  let exp := ((↑) : ℝ → UnitAddCircle)
  have cover : IsCoveringMap exp := AddCircle.isCoveringMap_coe 1
  have ef : exp ∘ u = exp ∘ v := funext fun x => (ag _).trans (e _ x.property)
  have uv := cover.eq_of_comp_eq cu cv ef ⟨a,left_mem_Icc.mpr p.lt.le⟩ eg
  have ev (t) (ht : t ∈ A) : g (f t) = unit a b t := congrFun uv ⟨t,ht⟩
  have ct : Continuous (fun x => clip (g x)) := by unfold clip; fun_prop
  refine ⟨⟨fun x => clip (g x),ct,fun x => clip_bounds _,?_⟩,?_⟩
  · intro x y hx he
    have mem {w : X} (hw : clip (g w) ∈ Ioo 0 1) : w ∈ f '' Ioo a b := by
      by_contra hn
      apply nonzero hw
      rw [clip_mid hw,ag,z w hn]
    obtain ⟨s,hs,rfl⟩ := mem hx
    obtain ⟨r,hr,rfl⟩ := mem (show clip (g y) ∈ Ioo 0 1 from he ▸ hx)
    have eq := (clip_mid hx).symm.trans (he.trans (clip_mid (he ▸ hx)))
    rw [ev s (Ioo_subset_Icc_self hs),ev r (Ioo_subset_Icc_self hr)] at eq
    exact congrArg _ ((unit_strict p.lt).injective eq)
  · intro t ht
    change clip (g (f t)) = _
    rw [ev t ht,clip_val (unit_range p.lt ht)]

theorem Patch.separates [T2Space X] (p : Patch f a b) (h : Lifts X)
    {x : X} (hx : x ∈ f '' Ioo a b) :
    ∃ c : Cut X, c.f x ∈ Ioo 0 1 ∧ (∃ y, c.f y < c.f x) ∧ ∃ z, c.f x < c.f z := by
  obtain ⟨c,e⟩ := p.cut h
  obtain ⟨t,ht,rfl⟩ := hx
  have m := unit_strict p.lt
  refine ⟨c,?_,⟨f a,?_⟩,⟨f b,?_⟩⟩
  · rw [e t (Ioo_subset_Icc_self ht)]
    exact ⟨div_pos (sub_pos.mpr ht.1) (sub_pos.mpr p.lt),
      (div_lt_one (sub_pos.mpr p.lt)).mpr (sub_lt_sub_right ht.2 _)⟩
  · rw [e a (left_mem_Icc.mpr p.lt.le),e t (Ioo_subset_Icc_self ht)]
    exact m ht.1
  rw [e b (right_mem_Icc.mpr p.lt.le),e t (Ioo_subset_Icc_self ht)]
  exact m ht.2

#print axioms Patch.cut
#print axioms Patch.separates
end PC3461.Line
end
