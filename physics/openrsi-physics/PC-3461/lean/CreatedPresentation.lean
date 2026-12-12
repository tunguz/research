import CreatedEinstein

/- Normalized descriptions can be obtained either from an arbitrary
input via reduction or by construction on the prescribed quotient.
In both cases the natural normalization is the same radial map. -/
open Set Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 1550000
noncomputable section
namespace PC3461.Created
open Original LensTorus Global PC3461.Field
variable {H J : Type*} [TopologicalSpace H] [AddAction Torus H]
    [TopologicalSpace J] [AddAction Torus J]
    {A : MetricAtlas H} {A' : MetricAtlas J}
    {F : H → ℝ} {F' : J → ℝ} {Λ : ℝ}
    {M N : Space} {m n : ℕ} [NeZero m] [NeZero n]
    {q : (ZMod m)ˣ} {w : (ZMod n)ˣ}

structure Presentation (A : MetricAtlas H) (F : H → ℝ) (Λ : ℝ) (M : Space) (q : (ZMod m)ˣ) where
  negative : Λ<0
  full : Full M
  twisted : Twisted M
  horizon : H ≃ₜ Horizon q
  forward : Carries (charts A F) (disks M q)
    ((product horizon).trans (homeo negative M q)) (-Λ)

def of_atlas (hl : Λ<0) (fa : Full M) (ha : Twisted M) (q : (ZMod m)ˣ) :
    Presentation (atlas hl fa ha q) (potential Λ M q) Λ M q where
  negative := hl
  full := fa
  twisted := ha
  horizon := Homeomorph.refl _
  forward := by
    have e : (product (Homeomorph.refl _)).trans (homeo hl M q)=homeo hl M q := by
      ext x : 1
      rfl
    rw [e]
    exact carries hl fa ha q

def of_reduction [T2Space H] [ContinuousVAdd Torus H] (α : Reduction A Λ F) :
    Presentation A F Λ α.space α.label where
  negative := α.model.p.neg
  full := α.complete.1
  twisted := α.complete.2.1
  horizon := α.model.φ
  forward := by
    have e : (product α.model.φ).trans (homeo α.model.p.neg α.space α.label)=α.map := by
      ext x : 1
      rfl
    rw [e]
    exact α.forward

namespace Presentation
variable (u : Presentation A F Λ M q) (v : Presentation A' F' Λ N w)

def map := (product u.horizon).trans (homeo u.negative M q)
def send (φ : Body H ≃ₜ Body J) := (u.map.symm.trans φ).trans v.map
def receive (φ : Spacetime q ≃ₜ Spacetime w) := (u.map.trans φ).trans v.map.symm
def conjugate (φ : H ≃ₜ J) := (u.horizon.symm.trans φ).trans v.horizon
def spatial (ψ : Horizon q ≃ₜ Horizon w) := (u.horizon.trans ψ).trans v.horizon.symm

include u in
theorem ne : -Λ ≠ 0 := neg_ne_zero.mpr u.negative.ne

theorem backward : Carries (disks M q) (charts A F) u.map.symm (-Λ)⁻¹ :=
  u.forward.symm (nonsingular A F) u.ne

theorem cancel (φ : Body H ≃ₜ Body J) : u.receive v (u.send v φ) = φ := by
  ext x : 1
  simp [send,receive]

theorem transport {φ : Body H ≃ₜ Body J} (h : Original.Preserves A F A' F' φ) :
    Atlas.Preserves M N q w (u.send v φ) := by
  have t := (u.backward.trans (original_iff.mp h) (charts_cover A F)).trans
    v.forward (charts_cover A' F')
  rw [one_mul,mul_inv_cancel₀ u.ne] at t
  exact atlas_iff.mpr t

theorem restore {φ : Spacetime q ≃ₜ Spacetime w} (h : Atlas.Preserves M N q w φ) :
    Original.Preserves A F A' F' (u.receive v φ) := by
  have t := (u.forward.trans (atlas_iff.mp h) (disks_cover u.twisted q)).trans
    v.backward (disks_cover v.twisted w)
  rw [one_mul,inv_mul_cancel₀ u.ne] at t
  exact original_iff.mpr t

theorem maps {φ : Body H ≃ₜ Body J} : Original.Preserves A F A' F' φ ↔
    Atlas.Preserves M N q w (u.send v φ) := by
  refine ⟨u.transport v,fun h => ?_⟩
  simpa only [u.cancel] using u.restore v h

include u v in
theorem classification : (∃ φ, Original.Preserves A F A' F' φ) ↔
    Resolution.Matches M N q w := by
  have t := Atlas.classification q w u.full v.full u.twisted v.twisted
  constructor
  · rintro ⟨φ,h⟩
    exact t.mp ⟨_,u.transport v h⟩
  intro h
  obtain ⟨φ,e⟩ := t.mpr h
  exact ⟨_,u.restore v e⟩

end Presentation
#print axioms of_atlas
#print axioms of_reduction
#print axioms Presentation.maps
#print axioms Presentation.classification
end PC3461.Created
end
