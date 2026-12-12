import LineInterior

/- Classification of a connected compact Hausdorff space with interval charts and global lifts of circle-valued functions. The endpoints are intrinsic. -/
open Set Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 1350000
noncomputable section
namespace PC3461.Line
variable {X : Type*} [TopologicalSpace X]

def EndPoint (x : X) := ∃ d : Cut X, At d x ∧ d.f x = 0

def Center (x : X) :=
  ∃ (f : ℝ → X) (a b : ℝ), Patch f a b ∧ x ∈ f '' Ioo a b

variable [T2Space X] [CompactSpace X] [ConnectedSpace X]
    (k : Boxes X) (l : Lifts X) (e : ∀ x : X, Center x ∨ EndPoint x)

omit [T2Space X] [CompactSpace X] [ConnectedSpace X] in
theorem incompatible {x : X} (h : Center x) : ¬ EndPoint x := by
  rintro ⟨d,q,z⟩
  obtain ⟨f,a,b,p,t,ht,rfl⟩ := h
  exact (middle p.cont p.inj ht d q).1.1.ne z.symm

include k l e

theorem span :
    ∃ (f : ℝ → X) (a b : ℝ), a < b ∧ ContinuousOn f (Icc a b) ∧ InjOn f (Icc a b) ∧
      f '' Icc a b = univ ∧ EndPoint (f a) ∧ EndPoint (f b) ∧
        ∀ t ∈ Ioo a b, ¬EndPoint (f t) := by
  obtain ⟨w⟩ := k.width l
  have ep (x y) (h : ∀ z, w.d z y ≤ w.d x y) : EndPoint x := by
    rcases e x with ⟨f,a,b,p,z⟩|q
    · obtain ⟨c,hc,lo,hi⟩ := p.separates l z
      exact (w.endpoint k.arcs h c hc lo hi).elim
    exact q
  obtain ⟨x,y,hx,hy,n⟩ := w.diameter k
  obtain ⟨f,g,u,c,co,inj,rfl,rfl⟩ := k.arcs x y
  have lt := c.lt_of_ne (fun eq => n (congrArg u eq))
  have ex := ep _ _ hx
  have ey := ep _ _ hy
  refine ⟨u,f,g,lt,co,inj,?_,ex,ey,?_⟩
  · have o : IsOpen (u '' Icc f g) := by
      rw [isOpen_iff_mem_nhds]
      rintro _ ⟨t,ht,rfl⟩
      rcases ht.1.eq_or_lt with h|h
      · subst t
        obtain ⟨d,kd,zd⟩ := ex
        exact end_open co inj (mem_image_of_mem _ (left_mem_Icc.mpr c)) lt d kd zd
      rcases ht.2.eq_or_lt with j|j
      · subst t
        obtain ⟨d,kd,zd⟩ := ey
        exact end_open co inj (mem_image_of_mem _ (right_mem_Icc.mpr c)) lt d kd zd
      obtain ⟨F,a,b,p,q⟩ := k (u t)
      obtain ⟨d,kd,_⟩ := At.of_box l p q
      exact (middle co inj ⟨h,j⟩ d kd).2
    exact IsClopen.eq_univ ⟨(isCompact_Icc.image_of_continuousOn co).isClosed,o⟩
      ⟨_,mem_image_of_mem _ (left_mem_Icc.mpr c)⟩
  rintro t ht ⟨d,q,z⟩
  exact (middle co inj ht d q).1.1.ne z.symm

theorem interval :
    ∃ σ : X ≃ₜ ↥(Icc (-1:ℝ) 1), ∀ x,
      EndPoint x ↔ (σ x).val = -1 ∨ (σ x).val = 1 := by
  obtain ⟨f,a,b,p,c,n,m,l,r,inter⟩ := span k l e
  let S := ↥(Icc (-1:ℝ) 1)
  let g (t : S) := a+(t.val+1)*(b-a)/2
  have ran (t : S) : g t ∈ Icc a b := by
    have ht := t.property
    unfold g
    constructor <;> nlinarith [ht.1,ht.2]
  have cf : Continuous (fun t => f (g t)) :=
    c.comp_continuous (by unfold g; fun_prop : Continuous g) ran
  have bij : Function.Bijective (fun t => f (g t)) := by
    constructor
    · intro s t h
      have eq := n (ran s) (ran t) h
      apply Subtype.ext
      unfold g at eq
      apply mul_right_cancel₀ (sub_ne_zero.mpr p.ne')
      linarith
    intro x
    obtain ⟨u,hu,rfl⟩ := show x ∈ f '' Icc a b by rw [m]; trivial
    let t : S := ⟨2*unit a b u-1,by
      have v := unit_range p hu
      constructor <;> linarith [v.1,v.2]⟩
    have h : g t = u := by
      have hp := sub_ne_zero.mpr p.ne'
      simp only [g,t,unit]
      field_simp
      ring
    exact ⟨t,congrArg f h⟩
  let F : S ≃ X := Equiv.ofBijective _ bij
  let H : S ≃ₜ X := Continuous.homeoOfEquivCompactToT2 (f:=F) cf
  refine ⟨H.symm,?_⟩
  intro x
  obtain ⟨t,rfl⟩ := H.surjective x
  rw [H.symm_apply_apply]
  change EndPoint (f (g t)) ↔ _
  have ht := t.property
  rcases ht.1.eq_or_lt with z|z
  · have eq : g t = a := by unfold g; rw [← z]; ring
    rw [eq]
    exact iff_of_true l (.inl z.symm)
  rcases ht.2.eq_or_lt with w|w
  · have eq : g t = b := by unfold g; rw [w]; ring
    rw [eq]
    exact iff_of_true r (.inr w)
  have v : g t ∈ Ioo a b := by unfold g; constructor <;> nlinarith
  exact iff_of_false (inter _ v) (not_or.mpr ⟨z.ne',w.ne⟩)

#print axioms incompatible
#print axioms span
#print axioms interval
end PC3461.Line
end
