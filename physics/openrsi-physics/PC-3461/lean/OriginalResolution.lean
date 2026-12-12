import OriginalNonstatic
import OriginalKerr
import SourcePairIndividual

/- Intrinsic input and precise global, horizon-section and local equivalence tests for negative cosmological constant. -/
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

variable {J : Type*} [TopologicalSpace J] [AddAction Torus J]
    {A' : MetricAtlas J} {F' : J → ℝ}
    {M N : Space} {m n : ℕ} [NeZero m] [NeZero n] {q : (ZMod m)ˣ} {w : (ZMod n)ˣ}

variable [T2Space H] [ContinuousVAdd Torus H]
    {W : Type*} [TopologicalSpace W] [CompactSpace W] [SimplyConnectedSpace W]
    [LocallyPathConnectedSpace W] {π : W → H}

theorem intrinsic (hl : Λ < 0) (h : Intrinsic.Vacuum A Λ F)
    (cov : IsCoveringMap π) (surj : Function.Surjective π) :
    ∃ α : Reduction A Λ F, Resolution.Complete Λ α.space ∧
      (∀ p : H, Nonempty (FundamentalGroup H p ≃* Multiplicative (ZMod α.order))) ∧
      Carries (charts A F) (disks α.space α.label) α.map (-Λ) ∧
      Carries (disks α.space α.label) (charts A F) α.map.symm (-Λ)⁻¹ ∧
      (∀ p, ∀ x ∈ domain A p, let b := Ricci.asChart (field A F p)
        Atlas.Lorentz (field A F p x) ∧ (∀ u, b.g x u u = field A F p x u) ∧
        Ricci.EinsteinAt Λ b x ∧ (∀ u w, AdSNormal.dg b x T u w = 0) ∧
        (r x=0 → (∀ u, b.g x T u = r u) ∧ b.g x T T=0 ∧ Ricci.conn b x T T=0)) ∧
      (∀ p, ∃ x ∈ domain A p, r x≠0 ∧
        ∃ u w z, Gaussian.wedge (Ricci.asChart (field A F p)) x u w z ≠ 0) ∧
      (α.Affine ↔ ∃ p : Kerr.Horizon, p.Λ=Λ ∧
        ∃ φ : Body H ≃ₜ Spacetime α.label,
          Carries (charts A F) (disks p.frame.space α.label) φ (-Λ)) := by
  obtain ⟨α,b,t,f,g⟩ := realization hl h cov surj
  exact ⟨α,b,t,f,g,fun _ _ hx => ⟨α.signature hx,α.square hx,α.einstein hx,α.kill hx,
    α.horizon hx⟩,α.nonstatic,α.kerr_global⟩

variable [T2Space J] [ContinuousVAdd Torus J]

theorem criterion (α : Reduction A Λ F) (β : Reduction A' Λ F') :
    let C := Resolution.Matches α.space β.space α.label β.label
    ((∃ φ, Preserves A F A' F' φ) ↔ C) ∧
    ((∃ φ, HorizonIso A A' φ) ↔ C) ∧
    (∀ V : ℝ, (∃ φ : OpenPartialHomeomorph (Body H) (Body J),
      (∀ y, (V,0,y) ∈ φ.source) ∧ PreservesOn A F A' F' φ) ↔ C) ∧
    (∀ x : Body H, (∃ φ : OpenPartialHomeomorph (Body H) (Body J),
      x ∈ φ.source ∧ PreservesOn A F A' F' φ) ↔ SameProfile α.space β.space) ∧
    (∀ Φ, Preserves A F A' F' Φ ↔ ∃ (c d : ℝ) (φ : H ≃ₜ J),
      c≠0 ∧ HorizonIso A A' φ ∧ ∀ V R p, Φ (V,R,p)=(c*V+d,R/c,φ p)) :=
  ⟨α.classification β,α.horizon_classification β,α.section_classification β,
    α.local_classification β,fun _ => α.individual β⟩

#print axioms intrinsic
#print axioms criterion
end PC3461.Original
end
