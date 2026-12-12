import LineWidth

/- A diameter pair exists by compactness and neither point is inside an open interval. -/
open Set Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 1350000
noncomputable section
namespace PC3461.Line
variable {X : Type*} [TopologicalSpace X]

namespace Width
variable (w : Width X) {x y z : X}
include w

theorem pos (h : Arc x y) (e : x ≠ y) : 0 < w.d x y := by
  obtain ⟨a,b,f,l,c,n,rfl,rfl⟩ := h
  have lt : a < b := l.lt_of_ne (fun eq => e (congrArg _ eq))
  have ce := (c a (left_mem_Icc.mpr l)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGT lt)
  have ee : ∀ᶠ t in 𝓝[>] a, t ∈ Ioo a b ∧ (f a ≠ f t → 0 < w.d (f a) (f t)) :=
    Eventually.and (eventually_mem_set.mpr (Ioo_mem_nhdsGT lt)) (ce.tendsto.eventually (w.detect (f a)))
  obtain ⟨t,ht,p⟩ := ee.exists
  have h := Ioo_subset_Icc_self ht
  have z := p (fun eq => ht.1.ne (n (left_mem_Icc.mpr l) h eq))
  rw [← w.add f c n h]
  exact add_pos_of_pos_of_nonneg z (w.nonneg _ _)

theorem on_arc (c : Cut X) (hx : c.f x ∈ Ioo 0 1) (h : Arc y z)
    (m : c.f x ∈ Icc (c.f y) (c.f z)) : w.d y x + w.d x z = w.d y z := by
  obtain ⟨a,b,f,l,cf,n,rfl,rfl⟩ := h
  obtain ⟨t,ht,eq⟩ := isPreconnected_Icc.intermediate_value
    (left_mem_Icc.mpr l) (right_mem_Icc.mpr l) (c.cont.comp_continuousOn cf) m
  rw [c.unique hx eq.symm]
  exact w.add f cf n ht

theorem endpoint (h : ∀ u v : X, Arc u v) (m : ∀ z, w.d z y ≤ w.d x y)
    (c : Cut X) (hc : c.f x ∈ Ioo 0 1)
    (lo : ∃ z, c.f z < c.f x) (hi : ∃ z, c.f x < c.f z) : False := by
  rcases le_total (c.f x) (c.f y) with r|r
  · obtain ⟨z,hz⟩ := lo
    have p := w.pos (h z x) (fun eq => hz.ne (congrArg _ eq))
    have e := w.on_arc c hc (h z y) ⟨hz.le,r⟩
    linarith [m z]
  obtain ⟨z,hz⟩ := hi
  have p := w.pos (h x z) (fun eq => hz.ne (congrArg _ eq))
  have e := w.on_arc c hc (h y z) ⟨r,hz.le⟩
  rw [w.symm y x,w.symm x z,w.symm y z] at e
  rw [w.symm x z] at p
  linarith [m z]

theorem diameter [CompactSpace X] [Nonempty X] [T2Space X] [PreconnectedSpace X]
    (h : Boxes X) :
    ∃ x y : X, (∀ z, w.d z y ≤ w.d x y) ∧ (∀ z, w.d z x ≤ w.d y x) ∧ x ≠ y := by
  obtain ⟨⟨x,y⟩,_,m⟩ := isCompact_univ.exists_isMaxOn univ_nonempty w.cont.continuousOn
  have e (u v : X) : w.d u v ≤ w.d x y := m (mem_univ (u,v))
  refine ⟨x,y,fun z => e z y,fun z => ?_,?_⟩
  · rw [w.symm z x,w.symm y x]
    exact e _ _
  intro eq
  obtain ⟨f,a,b,p,_⟩ := h x
  have s : f a ≠ f b := fun he => p.lt.ne
    (p.inj (left_mem_Icc.mpr p.lt.le) (right_mem_Icc.mpr p.lt.le) he)
  have c := e (f a) (f b)
  rw [eq,w.zero] at c
  exact (not_lt_of_ge c) (w.pos (h.arcs _ _) s)
end Width

#print axioms Width.pos
#print axioms Width.on_arc
#print axioms Width.endpoint
#print axioms Width.diameter
end PC3461.Line
end
