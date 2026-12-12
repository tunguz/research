import OriginalLocal

/- Kerr recognition from the original metric in any nonempty open patch, even across an axis, with no prescribed action on the horizon. -/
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

namespace Reduction
variable [ContinuousVAdd Torus H] [T2Space H] (α : Reduction A Λ F)

def Affine := ∃ μ s : ℝ, EqOn α.space.G (Kerr.G μ s) I

theorem kerr_necessary (p : Kerr.Horizon)
    {φ : OpenPartialHomeomorph (Body H) (Spacetime q)} (src : φ.source.Nonempty)
    (h : CarriesOn (charts A F) (disks p.frame.space q) φ (-Λ)) :
    α.Affine := by
  obtain ⟨x,m⟩ := src
  have t := α.backward.partial_map.trans h (charts_cover A F)
  rw [mul_inv_cancel₀ α.ne] at t
  refine Kerr.local_necessary α.complete.1 α.complete.2.1 p
    ⟨α.map x,?src⟩ (partial_iff.mpr t)
  refine ⟨trivial,?_⟩
  change α.map.symm (α.map x) ∈ φ.source
  rwa [α.map.symm_apply_apply]

theorem kerr_global :
    α.Affine ↔ ∃ p : Kerr.Horizon, p.Λ=Λ ∧
      ∃ φ : Body H ≃ₜ Spacetime α.label,
        Carries (charts A F) (disks p.frame.space α.label) φ (-Λ) := by
  constructor
  · intro h
    obtain ⟨p,e,φ,t⟩ := (Kerr.isometric α.model.p.neg α.complete.1 α.complete.2.1 α.label).mp h
    have c := α.forward.trans (atlas_iff.mp t) α.disks_cover_all
    rw [one_mul] at c
    exact ⟨p,e,_,c⟩
  rintro ⟨p,_,φ,h⟩
  exact α.kerr_necessary p (φ:=φ.toOpenPartialHomeomorph) ⟨α.map.symm (0,0,orbit α.label (initial 0)),trivial⟩ h.partial_map

theorem kerr_local (q : (ZMod m)ˣ) (x : Body H) :
    α.Affine ↔ ∃ p : Kerr.Horizon, p.Λ=Λ ∧
      ∃ φ : OpenPartialHomeomorph (Body H) (Spacetime q),
        x ∈ φ.source ∧ CarriesOn (charts A F) (disks p.frame.space q) φ (-Λ) := by
  constructor
  · intro h
    obtain ⟨p,e,φ,met⟩ := α.kerr_global.mp h
    obtain ⟨ψ,y,g⟩ := local_label p.frame.full p.frame.twisted q (φ x)
    have c := met.partial_map.trans g (disks_cover p.frame.twisted α.label)
    rw [one_mul] at c
    exact ⟨p,e,φ.toOpenPartialHomeomorph.trans ψ,⟨trivial,y⟩,c⟩
  rintro ⟨p,_,φ,hx,h⟩
  exact α.kerr_necessary p ⟨x,hx⟩ h
end Reduction

#print axioms Reduction.kerr_necessary
#print axioms Reduction.kerr_global
#print axioms Reduction.kerr_local
end PC3461.Original
end
