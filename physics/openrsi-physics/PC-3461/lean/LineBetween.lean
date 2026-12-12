import LineCut

/- Monotonicity of every global cut along every injective arc. -/
open Set Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 1350000
noncomputable section
namespace PC3461.Line
variable {X : Type*} [TopologicalSpace X]

/-- An intermediate level crossed twice by an injective arc would
contradict uniqueness of that level in the whole space. -/
private theorem no_peak {u : ℝ → ℝ} {a b t : ℝ} (ht : t ∈ Icc a b)
    (c : ContinuousOn u (Icc a b))
    (bd : ∀ s ∈ Icc a b, u s ∈ Icc 0 1)
    (n : ∀ r ∈ Icc a b, ∀ s ∈ Icc a b, u r ∈ Ioo 0 1 → u r = u s → r = s) :
    u t ≤ max (u a) (u b) := by
  by_contra! e
  obtain ⟨z,hz,ez⟩ := exists_between e
  have l := (le_max_left _ _).trans hz.le
  have r := (le_max_right _ _).trans hz.le
  have subl : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
  have subr : Icc t b ⊆ Icc a b := Icc_subset_Icc_left ht.1
  obtain ⟨p,hp,ep⟩ := isPreconnected_Icc.intermediate_value (left_mem_Icc.mpr ht.1)
    (right_mem_Icc.mpr ht.1) (c.mono subl) (show z ∈ Icc (u a) (u t) from ⟨l,ez.le⟩)
  obtain ⟨q,hq,eq⟩ := isPreconnected_Icc.intermediate_value (right_mem_Icc.mpr ht.2)
    (left_mem_Icc.mpr ht.2) (c.mono subr) (show z ∈ Icc (u b) (u t) from ⟨r,ez.le⟩)
  have h0 : 0 < z :=
    lt_of_le_of_lt ((bd _ (left_mem_Icc.mpr (ht.1.trans ht.2))).1.trans (le_max_left _ _)) hz
  have hit : u p ∈ Ioo 0 1 := ep.symm ▸ (show z ∈ Ioo 0 1 from ⟨h0,ez.trans_le (bd t ht).2⟩)
  have qp := n p (subl hp) q (subr hq) hit (ep.trans eq.symm)
  have pt := le_antisymm hp.2 (qp.symm ▸ hq.1)
  exact ez.ne (ep.symm.trans (congrArg u pt))

theorem Cut.between (d : Cut X) {f : ℝ → X} {a b t : ℝ}
    (c : ContinuousOn f (Icc a b)) (n : InjOn f (Icc a b)) (ht : t ∈ Icc a b) :
    d.f (f t) ∈ uIcc (d.f (f a)) (d.f (f b)) := by
  have l := no_peak (u:=d.f ∘ f) ht (d.cont.comp_continuousOn c)
    (fun _ _ => d.bounds _) (fun _ hx _ hy h e => n hx hy (d.unique h e))
  have h := no_peak (u:=fun t => 1-d.f (f t)) ht
    (continuousOn_const.sub (d.cont.comp_continuousOn c))
    (fun t _ => by
      have m := d.bounds (f t)
      constructor <;> linarith [m.1,m.2])
    (fun i hi j hj h e => by
      apply n hi hj
      exact d.unique (by constructor <;> linarith [h.1,h.2]) (by linarith))
  refine ⟨?_,l⟩
  apply min_le_iff.mpr
  rcases le_max_iff.mp h with h|h
  · left; linarith
  · right; linarith

theorem Cut.add (d : Cut X) {f : ℝ → X} {a b t : ℝ}
    (c : ContinuousOn f (Icc a b)) (n : InjOn f (Icc a b)) (ht : t ∈ Icc a b) :
    |d.f (f a)-d.f (f t)| + |d.f (f t)-d.f (f b)| = |d.f (f a)-d.f (f b)| := by
  rcases mem_uIcc.mp (d.between c n ht) with ⟨l,r⟩|⟨l,r⟩
  · rw [abs_of_nonpos (sub_nonpos.mpr l),abs_of_nonpos (sub_nonpos.mpr r),
      abs_of_nonpos (sub_nonpos.mpr (l.trans r))]
    ring
  rw [abs_of_nonneg (sub_nonneg.mpr r),abs_of_nonneg (sub_nonneg.mpr l),
    abs_of_nonneg (sub_nonneg.mpr (l.trans r))]
  ring

#print axioms Cut.between
#print axioms Cut.add
end PC3461.Line
end
