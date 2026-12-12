import ActionPhase

/- At a non-principal orbit the stabilizer is precisely a primitive
circle. A complementary integral direction acts freely along that
orbit and supplies its nonzero tangent. -/
open Set Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 1250000
noncomputable section
namespace PC3461.Action
open LensTorus Orbit

variable {H : Type*} [TopologicalSpace H] [AddAction Torus H] {p : H}

structure Axis (a : Normal p) (b : Frame) (P Q : Rod) : Prop where
  primitive : IsCoprime P.1 P.2
  basis : det P Q=1
  stabilizer : ∀ t : Torus, t +ᵥ p=p ↔ ∃ s, circle P s=t
  transverse : ∀ t : UnitAddCircle, circle Q t +ᵥ p=p → t=0
  tangent : ∃ c : ℝ, c ≠ 0 ∧ velocity a.chart (direction Q) = c • b.e
  rotation : ∀ t : UnitAddCircle, ∀ z : ℂ,
    R a.chart (circle P t) (b.combine (0,z))=b.combine (0,(t.toCircle:ℂ)*z)

theorem Axis.acts {a : Normal p} {b : Frame} {P Q : Rod} (u : Axis a b P Q)
    (t : UnitAddCircle) {z : ℂ} (hz : b.combine (0,z) ∈ a.chart.source) :
    circle P t +ᵥ a.chart (b.combine (0,z)) = a.chart (b.combine (0,(t.toCircle:ℂ)*z)) := by
  rw [a.radial _ ((u.stabilizer _).mpr ⟨_,rfl⟩) _ hz,u.rotation]

variable [T2Space H] [PreconnectedSpace H] [ContinuousVAdd Torus H]

theorem Aligned.axis {a : Normal p} {b : Frame} (d : Aligned a b) (g : Geometry H)
    (i : ¬ Function.Injective (velocity a.chart)) : ∃ P Q : Rod, Axis a b P Q := by
  obtain ⟨v,w,e,ne⟩ := Function.not_injective_iff.mp i
  obtain ⟨P,hP,h⟩ := d.primitive_axis g (sub_ne_zero.mpr ne) (by rw [map_sub,e,sub_self])
  obtain ⟨m,n,k⟩ := hP
  have hP : IsCoprime P.1 P.2 := ⟨m,n,k⟩
  let Q : Rod := (-n,m)
  have det1 : det P Q=1 := by dsimp [det,Q]; linear_combination k
  have stab (t : Torus) : t +ᵥ p=p ↔ ∃ s, circle P s=t := by
    constructor
    · intro ht
      let s := angle _ (d.norm _ ht)
      refine ⟨s,d.injective g (h s).1 ht ?_⟩
      rw [(h s).2]
      exact angle_to _ _
    rintro ⟨s,rfl⟩
    exact (h s).1
  refine ⟨P,Q,hP,det1,stab,?_,?_,?_⟩
  · intro t ht
    obtain ⟨s,hs⟩ := (stab _).mp ht
    have ht' : (det P Q).natAbs • t=0 := by
      apply (torsion_iff hP t).mp
      refine ⟨-s,?_⟩
      change circle P (-s)+circle Q t=0
      rw [← hs]
      simp [circle]
    simpa [det1] using ht'
  · have nv : velocity a.chart (direction Q) ≠ 0 := by
      intro ev
      obtain ⟨t,ht⟩ := g.free_of_fixed p
      obtain ⟨⟨s,u⟩,rfl⟩ := onto (show det P Q ≠ 0 by rw [det1]; decide) t
      obtain ⟨x,rfl⟩ := QuotientAddGroup.mk_surjective u
      apply ht
      change (circle P s+circle Q (↑x)) +ᵥ p = p
      rw [add_vadd,← flow_rod,a.kernel.mp ev x,(h s).1]
    let s := angle (-1) (by simp)
    have m : phase b (R a.chart (circle P s)) ≠ 1 := by
      rw [(h s).2,show (s.toCircle:ℂ) = -1 from angle_to _ _]
      norm_num
    obtain ⟨x,hx⟩ := Frame.pinned (d.oriented _ (h s).1) (d.fixed _ (h s).1) m
      (a.R_fix (h s).1 (direction Q))
    exact ⟨x,fun n => nv (by rw [hx,n,zero_smul]),hx⟩
  intro t z
  rw [d.rotate _ (h t).1,(h t).2]

theorem Geometry.isotropy (g : Geometry H) (a : Normal p) (o : Oriented a) :
    (Function.Injective (velocity a.chart) ∧ ∀ t : Torus, t +ᵥ p=p → t=0) ∨
    ∃ (b : Frame) (P Q : Rod), Axis a b P Q := by
  obtain ⟨b,hb⟩ := g.aligned a o
  by_cases hi : Function.Injective (velocity a.chart)
  · exact Or.inl ⟨hi,hb.full_rank g hi⟩
  exact Or.inr ⟨b,hb.axis g hi⟩

#print axioms Axis.acts
#print axioms Aligned.axis
#print axioms Geometry.isotropy
end PC3461.Action
end
