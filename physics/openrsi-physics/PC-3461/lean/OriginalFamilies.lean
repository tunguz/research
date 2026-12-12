import OriginalInverse

/- Metric tests in all original charts and in all completed solid-torus charts are instances of the same comparison. -/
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

def input (A : MetricAtlas H) (F : H → ℝ) (p : H) : Patch (Body H) :=
  ⟨domain A p,project A p,field A F p,opened A p,chart A p⟩

def disk (q : (ZMod m)ˣ) (s ψ : ℝ) (D : Atlas.Filling M s) : Patch (Spacetime q) :=
  ⟨Atlas.dom,Atlas.project q s ψ,D.field,Atlas.opened,Atlas.chart q s ψ⟩

def charts (A : MetricAtlas H) (F : H → ℝ) := range (input A F)

def disks (M : Space) (q : (ZMod m)ˣ) : Set (Patch (Spacetime q)) :=
  {U | ∃ (s ψ : ℝ) (D : Atlas.Filling M s), s^2=1 ∧ U=disk q s ψ D}

theorem charts_cover (A : MetricAtlas H) (F : H → ℝ) : Covers (charts A F) := by
  intro x
  obtain ⟨p,h⟩ := cover A x
  exact ⟨_,⟨p,rfl⟩,h⟩

theorem disks_cover (t : Twisted M) (q : (ZMod m)ˣ) : Covers (disks M q) := by
  intro x
  obtain ⟨s,ψ,h,i⟩ := Atlas.surj x
  exact ⟨_,⟨s,ψ,Atlas.resolve t h,h,rfl⟩,i⟩

theorem nonsingular (A : MetricAtlas H) (F : H → ℝ) : Nonsingular (charts A F) := by
  rintro _ ⟨p,rfl⟩ x hx f b c hc h
  exact rank hx F (f:=f) (b:=b) hc h

def Preserves (A : MetricAtlas H) (F : H → ℝ) (A' : MetricAtlas J) (F' : J → ℝ)
    (φ : Body H ≃ₜ Body J) :=
  ∀ p q, ∀ x ∈ domain A p, ∀ f : E → E, ContinuousAt f x → f x ∈ domain A' q →
    (∀ᶠ y in 𝓝 x, project A' q (f y) = φ (project A p y)) →
    ContDiffAt ℝ ∞ f x ∧ ∀ u, field A F p x u = field A' F' q (f x) (Jac f x u)

theorem original_iff {φ : Body H ≃ₜ Body J} : Preserves A F A' F' φ ↔
    Carries (charts A F) (charts A' F') φ 1 := by
  constructor
  · rintro h _ ⟨p,rfl⟩ _ ⟨q,rfl⟩ x hx f cf hf e
    obtain ⟨s,m⟩ := h p q x hx f cf hf e
    exact ⟨s,fun u => (m u).symm.trans (one_mul _).symm⟩
  intro h p q x hx f cf hf e
  obtain ⟨s,m⟩ := h _ ⟨p,rfl⟩ _ ⟨q,rfl⟩ x hx f cf hf e
  exact ⟨s,fun u => ((m u).trans (one_mul _)).symm⟩

theorem atlas_iff {φ : Spacetime q ≃ₜ Spacetime w} : Atlas.Preserves M N q w φ ↔
    Carries (disks M q) (disks N w) φ 1 := by
  constructor
  · rintro h _ ⟨s,ψ,D,hs,rfl⟩ _ ⟨t,χ,B,ht,rfl⟩ x hx f cf hf e
    obtain ⟨a,m⟩ := h _ _ _ _ hs ht D B x hx f cf hf e
    exact ⟨a,fun u => (m u).symm.trans (one_mul _).symm⟩
  intro h s ψ t χ hs ht D B x hx f cf hf e
  obtain ⟨a,m⟩ := h _ ⟨s,ψ,D,hs,rfl⟩ _ ⟨t,χ,B,ht,rfl⟩ x hx f cf hf e
  exact ⟨a,fun u => ((m u).trans (one_mul _)).symm⟩

#print axioms charts_cover
#print axioms disks_cover
#print axioms nonsingular
#print axioms original_iff
#print axioms atlas_iff
end PC3461.Original
end
