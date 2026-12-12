import GlobalSlope

/- Finish both branches of the profile comparison. The homogeneous
case does not require the local isometry to normalize the torus. -/
open Set Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace PC3461.Global
open AdSGeometry AdSTwist

variable {a b : Space} {s : Set E} {f : E → E} {c j : ℝ}

def Agrees (a b : Space) (s : Set E) (f : E → E) (u : ℝ) : Prop :=
  u^2 = 1 ∧ Same u a.G a.P a.Q b.G b.P b.Q ∧
    (Varying a → ∀ x ∈ s, X (f x) = u*X x ∧ slope f x = u)

theorem Scaled.nonconstant (h : Scaled a b s f c j) (vary : Varying a) :
    c = 1 ∧ a.K = b.K ∧ ∃ u, Agrees a b s f u := by
  obtain ⟨u,v,hu,df,af⟩ := h.affine vary
  obtain ⟨x,hx⟩ := h.connected.nonempty
  have eq (y) (hy : y ∈ s) : b.Q (X (f y)) = c*u^2*a.Q (X y) := by
    have a0 := (a.model.pg _ (Ioo_subset_Icc_self (h.left _ hy))).ne'
    have b0 := (b.model.pg _ (Ioo_subset_Icc_self (h.right _ hy))).ne'
    rw [(div_eq_iff b0).mp (h.areaEq vary hy),h.warpEq y hy,df y hy]
    field_simp
  have ey : line u v (X x) ∈ J := by rw [← af x hx]; exact h.right x hx
  have all : ∀ᶠ z in 𝓝 (X x), b.G (line u v z) = c*a.G z ∧
      b.P (line u v z) = c^2*a.P z ∧ b.Q (line u v z) = c*u^2*a.Q z := by
    filter_upwards [lift_mem h.dom hx] with z hz
    have e : X (f (liftX x z)) = line u v z := by rw [af _ hz,lift_x]
    rw [← e,h.warpEq _ hz,h.normEq _ hz,eq _ hz,lift_x]
    exact ⟨rfl,rfl,rfl⟩
  obtain ⟨hc,hv,sg,kk,same⟩ := rigidity a.model b.model hu (h.left x hx) ey
    (all.mono (fun _ ht => ht.1)) (all.mono (fun _ ht => ht.2.1)) (all.mono (fun _ ht => ht.2.2))
  exact ⟨hc,kk,u,sg,same,fun _ y hy => ⟨by simpa [line,hv] using af y hy,df y hy⟩⟩

/-- The image has radial extent, even for an arbitrary local isometry. -/
theorem Rel.extent (h : Rel a b s f) :
    ∃ l r, l < r ∧ ∀ t ∈ Ioo l r, ∃ y ∈ s, X (f y) = t := by
  let Y := ξ ∘ f
  have ne : ∃ x ∈ s, ∃ y ∈ s, Y x < Y y := by
    by_contra! hn
    obtain ⟨x,hx⟩ := h.connected.nonempty
    obtain ⟨u,hu⟩ := (h.bij x hx).2 AdSTwist.radial
    have dy := proj ξ (along (h.df hx) u)
    rw [hu,show ξ AdSTwist.radial = 1 from rfl] at dy
    apply (one_ne_zero : (1:ℝ) ≠ 0)
    apply dy.unique
    apply (hasDerivAt_const (0:ℝ) (Y x)).congr_of_eventuallyEq
    filter_upwards [ray_mem h.dom hx u] with t ht
    exact le_antisymm (hn x hx _ ht) (hn _ ht x hx)
  obtain ⟨x,hx,y,hy,lt⟩ := ne
  have cy : ContinuousOn Y s := ξ.continuous.comp_continuousOn
    (fun _ ht => (h.df ht).continuousAt.continuousWithinAt)
  exact ⟨Y x,Y y,lt,fun _ ht => h.connected.isPreconnected.intermediate_value
    hx hy cy (Ioo_subset_Icc_self ht)⟩

theorem Scaled.constantWarp (h : Scaled a b s f c j) (flat : ¬ Varying a) :
    c = 1 ∧ a.K = b.K ∧ ∃ u, Agrees a b s f u := by
  obtain ⟨m,ma⟩ := not_not.mp flat
  obtain ⟨x,hx⟩ := h.connected.nonempty
  have xi := h.left x hx
  have hom := homogeneous a.model xi
    ((isOpen_Ioo.eventually_mem xi).mono (fun _ ht => ma _ (Ioo_subset_Icc_self ht)))
  obtain ⟨l,r,lt,full⟩ := h.extent
  obtain ⟨z,hz⟩ := exists_between lt
  obtain ⟨w,hw,ew⟩ := full z hz
  have zi := h.right w hw
  rw [ew] at zi
  have hflat : ∀ᶠ y in 𝓝 z, b.G y = c*m := by
    filter_upwards [isOpen_Ioo.eventually_mem (show z ∈ Ioo l r from hz)] with y hy
    obtain ⟨t,ht,rfl⟩ := full y hy
    rw [h.warpEq _ ht,ma _ (Ioo_subset_Icc_self (h.left _ ht))]
  have hon := homogeneous b.model zi hflat
  have hm := (a.model.pg _ (Ioo_subset_Icc_self xi)).trans_eq (ma _ (Ioo_subset_Icc_self xi))
  have ratio := h.normEq x hx
  rw [(hom.2 _ (Ioo_subset_Icc_self xi)).2.1,
    (hon.2 _ (Ioo_subset_Icc_self (h.right x hx))).2.1] at ratio
  have e : c = 1 := by
    apply mul_left_cancel₀ (mul_ne_zero h.pos.ne' hm.ne')
    linear_combination -ratio/2
  subst c
  rw [one_mul] at hon
  refine ⟨rfl, hom.1.trans hon.1.symm,1,by norm_num,?_,fun hv => (flat hv).elim⟩
  intro y hy
  rw [one_mul]
  exact ⟨(hon.2 _ hy).1.trans (hom.2 _ hy).1.symm,
    (hon.2 _ hy).2.1.trans (hom.2 _ hy).2.1.symm,
    (hon.2 _ hy).2.2.trans (hom.2 _ hy).2.2.symm⟩

theorem Scaled.compare (h : Scaled a b s f c j) :
    c = 1 ∧ a.K = b.K ∧ ∃ u, Agrees a b s f u := by
  by_cases vary : Varying a
  · exact h.nonconstant vary
  exact h.constantWarp vary

#print axioms Scaled.nonconstant
#print axioms Rel.extent
#print axioms Scaled.constantWarp
#print axioms Scaled.compare
end PC3461.Global
end
