import OriginalGerm

/- Any small neighborhood detects precisely the scalar profile. A neighborhood of a complete horizon section detects the cyclic order and compatible label as well. -/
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

def PreservesOn (A : MetricAtlas H) (F : H → ℝ) (A' : MetricAtlas J) (F' : J → ℝ)
    (φ : OpenPartialHomeomorph (Body H) (Body J)) :=
  CarriesOn (charts A F) (charts A' F') φ 1

namespace Reduction
variable [T2Space H] [ContinuousVAdd Torus H] [T2Space J] [ContinuousVAdd Torus J]
    (α : Reduction A Λ F) (β : Reduction A' Λ F')

def transfer (φ : OpenPartialHomeomorph (Body H) (Body J)) : Throat.Map α.label β.label :=
  (α.map.symm.toOpenPartialHomeomorph.trans φ).trans β.map.toOpenPartialHomeomorph

theorem through {φ : OpenPartialHomeomorph (Body H) (Body J)}
    (h : PreservesOn A F A' F' φ) : Throat.AtlasTest α.space β.space (α.transfer β φ) := by
  apply partial_iff.mpr
  have e := (α.backward.partial_map.trans h (charts_cover A F)).trans β.forward.partial_map
    (charts_cover A' F')
  rw [one_mul,mul_inv_cancel₀ α.ne] at e
  exact e

omit [T2Space H] [ContinuousVAdd Torus H] [T2Space J] [ContinuousVAdd Torus J] in
theorem source {φ : OpenPartialHomeomorph (Body H) (Body J)} {x : Body H}
    (h : x ∈ φ.source) : α.map x ∈ (α.transfer β φ).source := by
  refine ⟨⟨trivial,?_⟩,trivial⟩
  change α.map.symm (α.map x) ∈ φ.source
  rwa [α.map.symm_apply_apply]

theorem profiles {φ : OpenPartialHomeomorph (Body H) (Body J)}
    (e : φ.source.Nonempty) (h : PreservesOn A F A' F' φ) : SameProfile α.space β.space := by
  obtain ⟨x,hx⟩ := e
  exact Kerr.local_profiles α.complete.1 β.complete.1 α.complete.2.1 β.complete.2.1
    ⟨_,α.source β hx⟩ (α.through β h)

theorem local_classification (x : Body H) :
    (∃ φ : OpenPartialHomeomorph (Body H) (Body J), x ∈ φ.source ∧ PreservesOn A F A' F' φ) ↔
      SameProfile α.space β.space := by
  constructor
  · rintro ⟨φ,hx,h⟩
    exact α.profiles β ⟨x,hx⟩ h
  intro s
  obtain ⟨ψ,y,j⟩ := germ α.complete.1 β.complete.1 α.complete.2.1 β.complete.2.1
    β.label (α.map x) s
  have k := (α.forward.partial_map.trans j α.disks_cover_all).trans
    β.backward.partial_map β.disks_cover_all
  rw [one_mul,inv_mul_cancel₀ α.ne] at k
  exact ⟨(α.map.toOpenPartialHomeomorph.trans ψ).trans β.map.symm.toOpenPartialHomeomorph,
    ⟨⟨trivial,y⟩,trivial⟩,k⟩

theorem section_classification (V : ℝ) :
    (∃ φ : OpenPartialHomeomorph (Body H) (Body J),
      (∀ y, (V,0,y) ∈ φ.source) ∧ PreservesOn A F A' F' φ) ↔
        Resolution.Matches α.space β.space α.label β.label := by
  constructor
  · rintro ⟨φ,hx,h⟩
    refine (Throat.atlas_classification α.label β.label V 0 α.complete.1 β.complete.1
      α.complete.2.1 β.complete.2.1).mp ⟨_,?_,α.through β h⟩
    intro z
    obtain ⟨y,rfl⟩ := α.model.φ.surjective z
    have j : α.map (V,0,y) = (V,0,α.model.φ y) := by
      change (V,0*_,_) = _
      rw [zero_mul]
    rw [← j]
    exact α.source β (hx _)
  intro h
  obtain ⟨φ,t⟩ := (α.classification β).mpr h
  exact ⟨φ.toOpenPartialHomeomorph,fun _ => trivial,(original_iff.mp t).partial_map⟩
end Reduction

#print axioms Reduction.through
#print axioms Reduction.source
#print axioms Reduction.profiles
#print axioms Reduction.local_classification
#print axioms Reduction.section_classification
end PC3461.Original
end
