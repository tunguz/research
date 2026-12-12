import OriginalFamilies
import RimResult

/- The comparison in both directions and the full isometry criterion expressed in arbitrary original spacetime charts. -/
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

structure Reduction (A : MetricAtlas H) (Λ : ℝ) (F : H → ℝ) where
  data : Field.Data H
  normal : MetricAtlas.Rechart A data
  line : Line.Model H
  track : Track data line
  model : Built track Λ
  equation : Intrinsic.Vacuum A Λ F
  potential : Continuous F

namespace Reduction
variable (α : Reduction A Λ F) (β : Reduction A' Λ F')

abbrev space := α.model.p.space
abbrev order := α.model.n
abbrev label := α.model.u
abbrev map := α.model.homeo

theorem complete : Resolution.Complete Λ α.space :=
  Resolution.complete α.model.p.neg α.model.p.full α.model.p.twisted

theorem disks_cover_all : Covers (disks α.space α.label) :=
  disks_cover α.model.p.twisted α.label

include α in
theorem ne : -Λ ≠ 0 := neg_ne_zero.mpr α.model.p.neg.ne

variable [T2Space H] [ContinuousVAdd Torus H]

theorem forward : Carries (charts A F) (disks α.space α.label) α.map (-Λ) := by
  rintro _ ⟨p,rfl⟩ _ ⟨s,ψ,D,hs,rfl⟩ x hx f cf hf e
  have h : Represents α.model A p s ψ f x := e
  exact ⟨h.smooth α.normal α.model.sphere hx hf cf,
    h.pull α.normal α.model.sphere α.equation α.potential D hs hx hf cf⟩

theorem backward : Carries (disks α.space α.label) (charts A F) α.map.symm (-Λ)⁻¹ :=
  α.forward.symm (nonsingular A F) α.ne

def send (φ : Body H ≃ₜ Body J) := (α.map.symm.trans φ).trans β.map
def receive (φ : Spacetime α.label ≃ₜ Spacetime β.label) := (α.map.trans φ).trans β.map.symm

omit [T2Space H] [ContinuousVAdd Torus H] in
theorem cancel (φ : Body H ≃ₜ Body J) : α.receive β (α.send β φ) = φ := by
  ext x : 1
  simp [send,receive]

variable [T2Space J] [ContinuousVAdd Torus J]

theorem transport {φ : Body H ≃ₜ Body J} (h : Preserves A F A' F' φ) :
    Atlas.Preserves α.space β.space α.label β.label (α.send β φ) := by
  have t := (α.backward.trans (original_iff.mp h) (charts_cover A F)).trans
    β.forward (charts_cover A' F')
  rw [one_mul,mul_inv_cancel₀ α.ne] at t
  exact atlas_iff.mpr t

theorem restore {φ : Spacetime α.label ≃ₜ Spacetime β.label}
    (h : Atlas.Preserves α.space β.space α.label β.label φ) :
    Preserves A F A' F' (α.receive β φ) := by
  have t := (α.forward.trans (atlas_iff.mp h) α.disks_cover_all).trans
    β.backward β.disks_cover_all
  rw [one_mul,inv_mul_cancel₀ α.ne] at t
  exact original_iff.mpr t

theorem maps {φ : Body H ≃ₜ Body J} : Preserves A F A' F' φ ↔
    Atlas.Preserves α.space β.space α.label β.label (α.send β φ) := by
  refine ⟨α.transport β,fun h => ?_⟩
  simpa only [α.cancel] using α.restore β h

theorem classification : (∃ φ, Preserves A F A' F' φ) ↔
    Resolution.Matches α.space β.space α.label β.label := by
  have t := Atlas.classification α.label β.label α.complete.1 β.complete.1
    α.complete.2.1 β.complete.2.1
  constructor
  · rintro ⟨φ,h⟩
    exact t.mp ⟨_,α.transport β h⟩
  intro h
  obtain ⟨φ,e⟩ := t.mpr h
  exact ⟨_,α.restore β e⟩
end Reduction

#print axioms Reduction.complete
#print axioms Reduction.forward
#print axioms Reduction.backward
#print axioms Reduction.maps
#print axioms Reduction.classification
end PC3461.Original
end
