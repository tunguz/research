import OriginalMaps
import IntrinsicPotential

/- From the original smooth horizon tensor equation, an effective torus action and a compact universal cover to a completed lens model. All chart comparisons include both axes. -/
open Set Matrix Filter Topology BiaxialHorizon
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace PC3461.Original
open PC3461.Bridge PC3461.Field LensTorus Polar Walk Orbit Global AdSGeometry
local notation "Jac" => AdSGeometry.D
variable {H : Type*} [TopologicalSpace H] [AddAction Torus H]
    {a : Data H} {d : Line.Model H} {k : Track a d}
    {A : MetricAtlas H} {Λ : ℝ} {F : H → ℝ}

variable [T2Space H] [ContinuousVAdd Torus H]
    {W : Type*} [TopologicalSpace W] [CompactSpace W] [SimplyConnectedSpace W]
    [LocallyPathConnectedSpace W] {π : W → H}

theorem reduce (hl : Λ < 0) (v : Intrinsic.Vacuum A Λ F)
    (cov : IsCoveringMap π) (surj : Function.Surjective π) :
    Nonempty (Reduction A Λ F) := by
  obtain ⟨a,⟨B⟩⟩ := A.normalize
  obtain ⟨d,k,_,_,_,_,_,_,_,_,eq,_⟩ := Intrinsic.produce B v cov surj
  obtain ⟨g⟩ := fix_gauge eq hl cov surj
  obtain ⟨o⟩ := construct g hl
  exact ⟨⟨a,B,d,k,o,v,v.continuous⟩⟩

theorem realization (hl : Λ < 0) (v : Intrinsic.Vacuum A Λ F)
    (cov : IsCoveringMap π) (surj : Function.Surjective π) :
    ∃ (α : Reduction A Λ F), Resolution.Complete Λ α.space ∧
      (∀ y : H, Nonempty (FundamentalGroup H y ≃* Multiplicative (ZMod α.order))) ∧
      Carries (charts A F) (disks α.space α.label) α.map (-Λ) ∧
      Carries (disks α.space α.label) (charts A F) α.map.symm (-Λ)⁻¹ := by
  obtain ⟨α⟩ := reduce hl v cov surj
  exact ⟨α,α.complete,α.model.topology,α.forward,α.backward⟩

#print axioms reduce
#print axioms realization
end PC3461.Original
end
