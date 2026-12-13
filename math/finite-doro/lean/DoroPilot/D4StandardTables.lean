import DoroPilot.D4Adjoint
import DoroPilot.AdjointLang

/-!
# Ordinary automorphism and involution data for split D₄

In the graph-field case the adjoint theorem gives inner-diagonal conjugacy.
The diagonal norm calculation and torus lifts then give inner conjugacy.
An alternative input uses the Lang map on a group of geometric points.
-/

namespace Doro.D4

variable {F : Type} [Field F] {Φ : Subgroup (MulAut (Projective F))}

/-- Surjectivity of the split torus onto the diagonal outer group. -/
def TorusLifts (D : OuterData F Φ) : Prop :=
  ∀ y ∈ D.diagonal, ∃ t, D.π t = y ∧ ToralAction t

/-- Involutions in the graph-field coset of the adjoint group form one
adjoint class. This is the graph-field case of GLS, Theorem 4.9.1. -/
def GraphFieldClasses (D : OuterData F Φ) : Prop :=
  ∀ f ∈ Φ, f ≠ 1 → f*f = 1 → ∀ a : MulAut (Projective F),
    a * (graphReflection F * f)⁻¹ ∈ D.inndiag → a*a = 1 →
    ∃ c ∈ D.inndiag, c*a*c⁻¹ = graphReflection F * f

theorem graph_field_square (f : MulAut (Projective F)) (hf : FieldAction f) (h : f*f = 1) :
    graphReflection F * f * (graphReflection F * f) = 1 := by
  have hs : graphReflection F * graphReflection F = 1 := (graphFrame F).σ_sq
  rw [← pow_two, (field_commute_reflection f hf).symm.mul_pow, pow_two, pow_two, hs, h, one_mul]

theorem graphFieldClasses_of_lang (D : OuterData F Φ)
    (h : ∀ f ∈ Φ, f ≠ 1 → f*f = 1 → LangData D.inndiag (graphReflection F * f)) :
    GraphFieldClasses D := by
  intro f hf hn he
  exact (h f hf hn he).conjugate (graph_field_square f (D.field_action f hf) he)

/-- Standard table inputs for the single remaining family. -/
structure AdjointData (D : OuterData F Φ) : Prop where
  two : AtMostTwoClasses (graphReflection F)
  torus : TorusLifts D
  field_class : GraphFieldClasses D

/-- Pass from the larger adjoint class to the prescribed inner coset. -/
theorem graphClassData_of_adjoint {D : OuterData F Φ} (A : AdjointData D) :
    GraphClassData F Φ where
  two := A.two
  field_pin f hf := field_pin_of_action f (D.field_action f hf)
  field_class := by
    rintro f hf hn a ⟨g, hg⟩ ha
    have hfg := D.field_action f hf
    have hi : D.π (MulAut.conj g) = 1 := by
      rw [← MonoidHom.mem_ker, D.kernel]
      exact ⟨g,rfl⟩
    have hcoset : D.π a = D.π (graphReflection F * f) := by
      rw [hg, mul_assoc, map_mul, hi, one_mul]
    have fp : D.fieldMap (D.π (graphReflection F)) = 1 := D.graph_field s3PermFrame.σ
    have ff : D.fieldMap (D.π f) = (⟨f,hf⟩ : Φ) := D.field_section ⟨f,hf⟩
    have fa : D.fieldMap (D.π a) = (⟨f,hf⟩ : Φ) := by
      rw [hcoset, map_mul, map_mul, fp, ff, one_mul]
    have fsq : f*f = 1 := by
      have e := congrArg D.fieldMap (congrArg D.π ha)
      rw [map_mul, map_mul, fa, map_one, map_one] at e
      exact congrArg Subtype.val e
    apply D.correct_conjugator hcoset (graph_field_square f hfg fsq)
    · simpa only [map_mul, map_inv] using
        congrArg D.π (OuterData.graph_field_inverts f hfg)
    · intro y hy
      obtain ⟨t,ht,tor⟩ := A.torus y hy
      exact ⟨t, ht, toral_commute_twist f t hfg tor⟩
    · apply A.field_class f hf hn fsq a _ ha
      change D.π _ ∈ D.diagonal
      rw [map_mul, map_inv, hcoset, mul_inv_cancel]
      exact D.diagonal.one_mem

end Doro.D4
