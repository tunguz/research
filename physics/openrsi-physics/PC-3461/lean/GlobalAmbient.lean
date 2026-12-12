import GlobalLattice

/- A spacetime homeomorphism with local isometric lifts where both
regular charts apply. The two-axis locus is detected from the square
of the centered volume coordinate, which extends continuously. -/
open Set Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace PC3461.Global
open AdSGeometry

def band : Set E := {x | X x ∈ J}

theorem band_open : IsOpen band := isOpen_Ioo.preimage ξ.continuous

theorem origin : (0 : E) ∈ band := by
  change (0:ℝ) ∈ Ioo (-1 : ℝ) 1
  constructor <;> norm_num

theorem band_connected : IsConnected band :=
  ⟨⟨_,origin⟩, ((convex_Ioo (-1:ℝ) 1).linear_preimage ξ.toLinearMap).isPreconnected⟩

variable {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    {π : E → Y} {ρ : E → Z} {a b : Space} {R : Y → ℝ} {S : Z → ℝ} {φ : Y ≃ₜ Z}

/-- A topological condition on a single completion. The function R is
the square of X. This condition says nothing about isometries. -/
structure Ambient (π : E → Y) (R : Y → ℝ) : Prop where
  radius : ∀ t ∈ band, R (π t) = X t ^ 2
  axes : ∀ y, y ∈ π '' band ↔ R y ≠ 1
  cont : Continuous R
  dense : Dense (π '' band)

/-- A local chart description only where both points are regular. -/
def Overlap (a b : Space) (π : E → Y) (ρ : E → Z) (φ : Y → Z) : Prop :=
  ∀ x ∈ band, φ (π x) ∈ ρ '' band →
    ∃ s f, x ∈ s ∧ PatchIso a b s f ∧ ∀ z ∈ s, ρ (f z) = φ (π z)

def Lifts (a b : Space) (π : E → Y) (ρ : E → Z) (φ : Y → Z) : Prop :=
  ∀ x ∈ band, ∃ s f, x ∈ s ∧ PatchIso a b s f ∧ ∀ z ∈ s, ρ (f z) = φ (π z)

theorem Ambient.isOpen (h : Ambient π R) : IsOpen (π '' band) := by
  have e : π '' band = R ⁻¹' {y | y ≠ 1} := Set.ext h.axes
  rw [e]
  exact isOpen_ne.preimage h.cont

/-- In the nonhomogeneous case the squared interval coordinate is
preserved on the entire spacetime, including the exceptional fibers. -/
theorem Overlap.radius (src : Ambient π R) (tgt : Ambient ρ S)
    (ha : Twisted a) (vary : Varying a) (h : Overlap a b π ρ φ) :
    ∀ y, S (φ y) = R y := by
  have d := src.dense.inter_of_isOpen_left (tgt.dense.preimage φ.isOpenMap) src.isOpen
  have e : EqOn (S ∘ φ) R (π '' band ∩ φ ⁻¹' (ρ '' band)) := by
    rintro _ ⟨⟨x,hx,rfl⟩,hy⟩
    obtain ⟨s,f,hs,iso,rep⟩ := h x hx hy
    obtain ⟨_,u,sg,_,act⟩ := rigid iso (Real.sqrt_pos.mpr ha.pos).ne' ha.law
    rw [Function.comp_apply,← rep x hs,tgt.radius _ (iso.right x hs),src.radius _ hx,
      (act vary x hs).1,mul_pow,sg,one_mul]
  exact fun y => e.of_subset_closure (tgt.cont.comp φ.continuous).continuousOn
    src.cont.continuousOn (subset_univ _) (fun z _ => d z) (mem_univ y)

theorem Overlap.regular (src : Ambient π R) (tgt : Ambient ρ S)
    (ha : Twisted a) (vary : Varying a) (h : Overlap a b π ρ φ) :
    (∀ y, φ y ∈ ρ '' band ↔ y ∈ π '' band) ∧ Lifts a b π ρ φ := by
  have reg (y) : φ y ∈ ρ '' band ↔ y ∈ π '' band := by
    rw [src.axes,tgt.axes,h.radius src tgt ha vary]
  exact ⟨reg,fun x hx => h x hx ((reg _).mpr ⟨x,hx,rfl⟩)⟩

theorem Lifts.fiber (h : Lifts a b π ρ φ) {x : E} (hx : x ∈ band) :
    LocalLifts a b ρ (φ ∘ π) x :=
  fun w => h _ (show X (shift x w) ∈ J by rw [shift_X]; exact hx)

variable {m n : ℕ} [NeZero m] [NeZero n] {p q r d : Plane}

theorem globalLabels {v : (ZMod m)ˣ} {w : (ZMod n)ˣ}
    (src : Ambient π R) (tgt : Ambient ρ S)
    (pr : Projects (Lens.periodGroup v p q) π) (pt : Projects (Lens.periodGroup w r d) ρ)
    (axes : LensRods.Twisting a.data p q) (axes' : LensRods.Twisting b.data r d)
    (ha : Twisted a) (hb : Twisted b) (vary : Varying a) (h : Overlap a b π ρ φ) :
    m = n ∧ a.K = b.K ∧
      ∃ u : ℝ, u^2 = 1 ∧ Same u a.G a.P a.Q b.G b.P b.Q ∧
        HEq w (if swap u then v⁻¹ else v) :=
  labels pr pt axes axes' ha hb vary φ.injective ((h.regular src tgt ha vary).2.fiber origin)

#print axioms band_connected
#print axioms Overlap.radius
#print axioms Overlap.regular
#print axioms globalLabels
end PC3461.Global
end
