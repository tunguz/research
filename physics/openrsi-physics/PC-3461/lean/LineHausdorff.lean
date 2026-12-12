import LineQuotient

/- The actual quotient is Hausdorff and the primitive circle is constant on each axis orbit. -/
open Set Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 1350000
noncomputable section
namespace PC3461.Line
variable {X : Type*} [TopologicalSpace X]
open LensTorus Orbit
variable {H : Type*} [TopologicalSpace H] [AddAction Torus H]
    {q : H → X} (h : Action.Quotient q)

variable [ContinuousVAdd Torus H]
include h

theorem orbit_open : IsOpenMap q := by
  intro U hu
  have eq : q ⁻¹' (q '' U) = ⋃ t : Torus, (t +ᵥ ·) ⁻¹' U := by
    ext x
    constructor
    · rintro ⟨y,hy,e⟩
      obtain ⟨t,ht⟩ := (h.fibers x y).mp e.symm
      exact mem_iUnion.mpr ⟨t,show t +ᵥ x ∈ U by rwa [ht]⟩
    intro hx
    obtain ⟨t,ht⟩ := mem_iUnion.mp hx
    exact ⟨t +ᵥ x,ht,((h.fibers x _).mpr ⟨t,rfl⟩).symm⟩
  rw [← h.topology.isCoinducing.isOpen_preimage,eq]
  exact isOpen_iUnion fun t => hu.preimage (continuous_const.vadd continuous_id')

theorem hausdorff [T2Space H] [CompactSpace H] : T2Space X := by
  have o := orbit_open h
  have c := h.topology.continuous
  have s := h.topology.surjective
  have p := (o.prodMap o).isQuotientMap (c.prodMap c) (s.prodMap s)
  let F : H × Torus → H × H := fun a => (a.1,a.2 +ᵥ a.1)
  have eq : (Prod.map q q) ⁻¹' diagonal X = range F := by
    ext ⟨y,z⟩
    change q y = q z ↔ _
    constructor
    · intro e
      obtain ⟨t,rfl⟩ := (h.fibers _ _).mp e
      exact ⟨(y,t),rfl⟩
    rintro ⟨⟨u,t⟩,e⟩
    change (u,t +ᵥ u) = (y,z) at e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    exact (h.fibers _ _).mpr ⟨t,rfl⟩
  rw [t2_iff_isClosed_diagonal,← p.isCoinducing.isClosed_preimage,eq]
  have e : Continuous F := continuous_fst.prodMk (continuous_snd.vadd continuous_fst)
  exact (isCompact_range e).isClosed

omit [ContinuousVAdd Torus H] in
theorem same_axis {x y : H} (he : q x = q y) (P : Rod) (a : AxisAt x P) : AxisAt y P := by
  obtain ⟨s,rfl⟩ := (h.fibers _ _).mp he
  refine ⟨a.1,fun t => ?_⟩
  rw [← a.2 t,← add_vadd,add_comm,add_vadd]
  constructor
  · intro e
    simpa only [neg_vadd_vadd] using congrArg (fun a => (-s) +ᵥ a) e
  exact fun e => congrArg (s +ᵥ ·) e

#print axioms orbit_open
#print axioms hausdorff
#print axioms same_axis
end PC3461.Line
end
