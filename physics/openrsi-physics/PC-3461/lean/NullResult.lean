import NullInduced
import CreatedClassification

/- Every completed normalized profile yields an actual smooth horizon pair satisfying the intrinsic vacuum equation in every test chart. Both types of isometry have the same profile and label rule. -/
open Set Filter Topology
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
namespace PC3461.Created
open Global LensTorus PC3461.Field Original
variable {m n : ℕ} [NeZero m] [NeZero n] {Λ : ℝ} {M N : Space}
    {H : Type*} [TopologicalSpace H] [AddAction Torus H] {A : MetricAtlas H} {F : H → ℝ}

theorem five (hl : Λ < 0) (fa : Full M) (ha : Twisted M) (q : (ZMod n)ˣ) :
    Null.Vacuum5 (atlas hl fa ha q) Λ (potential Λ M q) := by
  have e := einstein hl fa ha q
  exact ⟨fun p _ hu => chart_smooth hl fa ha q p hu,fun p x hx => (e p x hx).1,
    fun p x hx => (e p x hx).2⟩

theorem vacuum (hl : Λ < 0) (fa : Full M) (ha : Twisted M) (q : (ZMod n)ˣ) :
    Intrinsic.Vacuum (atlas hl fa ha q) Λ (potential Λ M q) := (five hl fa ha q).vacuum

theorem classification (hl : Λ < 0) (fa : Full M) (ha : Twisted M)
    (fb : Full N) (hb : Twisted N) (q : (ZMod m)ˣ) (w : (ZMod n)ˣ) :
    let A := atlas hl fa ha q
    let B := atlas hl fb hb w
    ((∃ φ, HorizonIso A B φ) ↔ Resolution.Matches M N q w) ∧
    ((∃ φ, Original.Preserves A (potential Λ M q) B (potential Λ N w) φ) ↔
      Resolution.Matches M N q w) :=
  ⟨(of_atlas hl fa ha q).horizon_classification (of_atlas hl fb hb w)
    (vacuum hl fa ha q) (vacuum hl fb hb w),
    (of_atlas hl fa ha q).classification (of_atlas hl fb hb w)⟩

variable [T2Space H] [ContinuousVAdd Torus H]
theorem comparison (α : Reduction A Λ F) (hl : Λ < 0) (fb : Full N) (hb : Twisted N)
    (w : (ZMod n)ˣ) :
    let B := atlas hl fb hb w
    ((∃ φ, HorizonIso A B φ) ↔ Resolution.Matches α.space N α.label w) ∧
    ((∃ φ, Original.Preserves A F B (potential Λ N w) φ) ↔
      Resolution.Matches α.space N α.label w) :=
  ⟨(of_reduction α).horizon_classification (of_atlas hl fb hb w)
    α.equation (vacuum hl fb hb w),
    (of_reduction α).classification (of_atlas hl fb hb w)⟩

#print axioms five
#print axioms vacuum
#print axioms classification
#print axioms comparison
end PC3461.Created
end
