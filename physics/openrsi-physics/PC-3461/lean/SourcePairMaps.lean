import SourcePairSplit

/- The conjugation between the two descriptions of horizon pairs
works on each individual map and preserves the radial factor. -/
open Set Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 1750000
noncomputable section
namespace PC3461.Original.Reduction
open PC3461.Field LensTorus Global
variable {H J : Type*} [TopologicalSpace H] [AddAction Torus H]
    [TopologicalSpace J] [AddAction Torus J]
    {A : MetricAtlas H} {A' : MetricAtlas J}
    {F : H → ℝ} {F' : J → ℝ} {Λ : ℝ}
    (α : Reduction A Λ F) (β : Reduction A' Λ F')

def conjugate (φ : H ≃ₜ J) : Horizon α.label ≃ₜ Horizon β.label :=
  (α.model.φ.symm.trans φ).trans β.model.φ

theorem spatial_roundtrip (φ : H ≃ₜ J) : α.spatial β (α.conjugate β φ)=φ := by
  ext x : 1
  simp [spatial,conjugate]

theorem factor {ψ : Horizon α.label ≃ₜ Horizon β.label}
    (h : Pair.Preserves α.space β.space α.label β.label ψ) :
    ∀ z, β.space.G (radialCoord β.label (ψ z))=α.space.G (radialCoord α.label z) := by
  have k : Atlas.Preserves α.space β.space α.label β.label (product ψ) :=
    (Pair.product_iff α.complete.1 β.complete.1 α.complete.2.1 β.complete.2.1).mp h
  obtain ⟨_,_,_,e⟩ := separated α.complete.1 β.complete.1 α.complete.2.1 β.complete.2.1 k
  exact fun z => (e 0 0 z).2

variable [T2Space H] [ContinuousVAdd Torus H] [T2Space J] [ContinuousVAdd Torus J]

theorem spatial_isometry {ψ : Horizon α.label ≃ₜ Horizon β.label}
    (h : Pair.Preserves α.space β.space α.label β.label ψ) : HorizonIso A A' (α.spatial β ψ) := by
  have k : Atlas.Preserves α.space β.space α.label β.label (product ψ) :=
    (Pair.product_iff α.complete.1 β.complete.1 α.complete.2.1 β.complete.2.1).mp h
  have t := α.restore β k
  rw [α.receive_spatial β (α.factor β h)] at t
  exact restrict_product t

theorem horizon_maps {φ : H ≃ₜ J} : HorizonIso A A' φ ↔
    Pair.Preserves α.space β.space α.label β.label (α.conjugate β φ) := by
  constructor
  · intro h
    have k := α.transport β (h.product_isometry α.equation β.equation)
    apply (Pair.product_iff α.complete.1 β.complete.1 α.complete.2.1 β.complete.2.1).mpr
    apply change_base α.complete.1 β.complete.1 α.complete.2.1 β.complete.2.1 k (d:=0) one_ne_zero
    intro V R z
    rw [one_mul,add_zero,div_one]
    rfl
  intro h
  simpa only [α.spatial_roundtrip β] using α.spatial_isometry β h

#print axioms factor
#print axioms horizon_maps
end PC3461.Original.Reduction
end
