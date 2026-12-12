import ActionResult
import LineOrbit

/- From an effective action in normal charts and a compact simply connected cover. No interval or orbit type is assumed. -/
open Set Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 1350000
noncomputable section
namespace PC3461.Line
variable {X : Type*} [TopologicalSpace X]
open LensTorus Orbit
variable {H : Type*} [TopologicalSpace H] [AddAction Torus H]

structure Model (H : Type*) [TopologicalSpace H] [AddAction Torus H] where
  σ : H → Segment
  quotient : Action.Quotient σ
  free : ∀ p, (σ p).val ∈ Global.J → FreeAt p
  end_axis : ∀ p, (σ p).val = -1 ∨ (σ p).val = 1 → ∃ P, AxisAt p P
variable [T2Space H] [ContinuousVAdd Torus H]
    {W : Type*} [TopologicalSpace W] [CompactSpace W]
    [SimplyConnectedSpace W] [LocallyPathConnectedSpace W] {π : W → H}
    (cov : IsCoveringMap π) (surj : Function.Surjective π)

open PC3461.Action
include cov surj
theorem model (g : Geometry H) : Nonempty (Model H) := by
  have : ConnectedSpace H := surj.connectedSpace cov.continuous
  obtain ⟨P,Q,d,σ,e⟩ := diagram cov surj quotient (general_local_slice quotient g)
  have h : Action.Quotient d.σ := by
    refine ⟨?_,d.fibers⟩
    rw [e]
    exact σ.isQuotientMap.comp quotient.topology
  obtain ⟨w,hw⟩ := d.diagram
  refine ⟨⟨d.σ,h,?_,?_⟩⟩
  · intro p hp t ht
    obtain ⟨s,he⟩ := (h.fibers _ p).mp (hw (d.σ p))
    apply w.interior _ hp t
    rw [← he,← add_vadd,add_comm,add_vadd] at ht
    simpa only [neg_vadd_vadd] using congrArg (fun z => (-s) +ᵥ z) ht
  rintro p (l|r)
  · exact ⟨P,d.prim₁,d.left p l⟩
  exact ⟨Q,d.prim₂,d.right p r⟩

theorem closed_action (g : Geometry H) :
    ∃ (P Q : Rod) (d : Slice P Q H) (σ : Space H ≃ₜ Segment)
      (n : ℕ) (_ : NeZero n) (u : (ZMod n)ˣ) (F : H ≃ₜ Global.Horizon u),
        (det P Q).natAbs = n ∧ (turns P Q).ker = deck u ∧ periods P Q = LensLattice.lattice u ∧
        Glued d u F ∧ (∀ y, Global.radialCoord u (F y) = (σ (project y)).val) ∧
        ∀ y, Nonempty (FundamentalGroup H y ≃* Multiplicative (ZMod n)) := by
  have : ConnectedSpace H := surj.connectedSpace cov.continuous
  exact universal cov surj (general_local_slice quotient g)

#print axioms model
#print axioms closed_action
end PC3461.Line
end
