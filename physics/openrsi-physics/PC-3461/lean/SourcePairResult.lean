import SourcePairRestriction

/- The ordered-section and period criterion characterizes equivalence
of the original horizon pairs, including their singular orbits. -/
open Set Filter Topology
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1850000
noncomputable section
namespace PC3461.Original
open PC3461.Field LensTorus Global

theorem canonical_pair {M N : Space} {m n : ℕ} [NeZero m] [NeZero n]
    {q : (ZMod m)ˣ} {w : (ZMod n)ˣ} (fa : Full M) (fb : Full N) (ha : Twisted M) (hb : Twisted N)
    (same : Resolution.Matches M N q w) :
    ∃ ψ : Horizon q ≃ₜ Horizon w, Atlas.Preserves M N q w (product ψ) ∧
      ∀ y, N.G (radialCoord w (ψ y))=M.G (radialCoord q y) := by
  obtain ⟨rfl,kk,u,sg,g,l⟩ := same
  have h := eq_of_heq l
  refine ⟨exchangeHomeo h,Atlas.extend fa fb ha hb (sufficient fa fb ha hb kk sg g h),?_⟩
  intro y
  obtain ⟨z,rfl⟩ := orbit_surj _ y
  change N.G (coord (exchange (swap u) z))=M.G (coord z)
  obtain ⟨s,e⟩ := point_surj z
  have eq : coord (exchange (swap u) z)=u*coord z := by
    have p := exchange_point sg (coord_mem z) s
    rw [e] at p
    rw [p]
    apply coord_point
    rcases sq_eq_one_iff.mp sg with h'|h' <;> rw [h'] <;>
      constructor <;> linarith [(coord_mem z).1,(coord_mem z).2]
  rw [eq]
  exact (g _ (coord_mem z)).1

namespace Reduction
variable {H J : Type*} [TopologicalSpace H] [AddAction Torus H]
    [TopologicalSpace J] [AddAction Torus J]
    {A : MetricAtlas H} {A' : MetricAtlas J}
    {F : H → ℝ} {F' : J → ℝ} {Λ : ℝ}
    (α : Reduction A Λ F) (β : Reduction A' Λ F')

def spatial (ψ : Horizon α.label ≃ₜ Horizon β.label) :=
  (α.model.φ.trans ψ).trans β.model.φ.symm

theorem receive_spatial {ψ : Horizon α.label ≃ₜ Horizon β.label}
    (g : ∀ y, β.space.G (radialCoord β.label (ψ y))=α.space.G (radialCoord α.label y)) :
    α.receive β (product ψ) = product (α.spatial β ψ) := by
  ext x : 1
  have h : β.model.radius (ψ (α.model.φ x.2.2)) = α.model.radius (α.model.φ x.2.2) :=
    congrArg (fun t => -Λ/t) (g _)
  change (x.1,x.2.1*α.model.radius (α.model.φ x.2.2)/β.model.radius (ψ (α.model.φ x.2.2)),
      β.model.φ.symm (ψ (α.model.φ x.2.2))) = (x.1,x.2.1,β.model.φ.symm (ψ (α.model.φ x.2.2)))
  rw [h,mul_div_cancel_right₀ _ (α.model.radius_pos _).ne']

variable [T2Space H] [ContinuousVAdd Torus H] [T2Space J] [ContinuousVAdd Torus J]

theorem horizon_classification : (∃ φ, HorizonIso A A' φ) ↔
    Resolution.Matches α.space β.space α.label β.label := by
  constructor
  · rintro ⟨φ,h⟩
    exact (Atlas.classification α.label β.label α.complete.1 β.complete.1
      α.complete.2.1 β.complete.2.1).mp
      ⟨_,α.transport β (h.product_isometry α.equation β.equation)⟩
  intro same
  obtain ⟨ψ,e,g⟩ := canonical_pair α.complete.1 β.complete.1 α.complete.2.1 β.complete.2.1 same
  have h := α.restore β e
  rw [α.receive_spatial β g] at h
  exact ⟨_,restrict_product h⟩

include α β in
theorem horizon_iff_spacetime : (∃ φ, HorizonIso A A' φ) ↔
    ∃ Φ, Preserves A F A' F' Φ :=
  (α.horizon_classification β).trans (α.classification β).symm

end Reduction
#print axioms canonical_pair
#print axioms Reduction.horizon_classification
#print axioms Reduction.horizon_iff_spacetime
end PC3461.Original
end
