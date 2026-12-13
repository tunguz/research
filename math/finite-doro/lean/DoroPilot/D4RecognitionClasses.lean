import DoroPilot.OuterStructure
import DoroPilot.D4RecognitionPairs
import DoroPilot.DiagonalTriality

/-!
# Identifying the graph reflection from involution classes

Compare the rotation on conjugacy classes with commutators of the involution
representatives. A commutator fixed by the pinned rotation must cube to one.
-/

namespace Doro.D4

variable {B : Type*} [Group B]

/-- Conjugacy by the inner automorphisms of the base group. -/
def InnerConjugate (a b : MulAut B) : Prop :=
  ∃ c, MulAut.conj c * a * (MulAut.conj c)⁻¹ = b

/-- Test a representative of any inner class of the given reflection against
the standard fixed group. No conjugacy statement about the rotation is used. -/
theorem class_cube {R r s b : MulAut B}
    (T : AutomorphismTriality r s) (hr : ∃ g, r = MulAut.conj g * R)
    (hb : InnerConjugate s b) (x : B) (he : R (x⁻¹ * b x) = x⁻¹ * b x) :
    (x⁻¹ * b x)^3 = 1 := by
  obtain ⟨g, hg⟩ := hr
  obtain ⟨c,hc⟩ := hb
  let d := MulAut.conj c
  have T' : AutomorphismTriality (d*r*d⁻¹) (d*s*d⁻¹) := T.transport d.symm
  dsimp only [d] at T'
  rw [hc] at T'
  apply T'.cube_of_isConj
  have e : MulAut.conj c * r * (MulAut.conj c)⁻¹ = MulAut.conj (c*g*(R c)⁻¹) * R := by
    rw [hg, map_mul, map_mul, map_inv, ← map_inv MulAut.conj c, mul_assoc,
      mul_assoc, conj_through, map_inv, map_inv]
    group
  rw [e, MulAut.mul_apply, he]
  apply IsConj.symm
  exact isConj_iff.mpr ⟨_, rfl⟩

/-- At most two inner classes of involutions in the specified outer coset.
The three representatives in this definition need not generate any subgroup. -/
def AtMostTwoClasses (S : MulAut B) : Prop :=
  ∀ a b c : MulAut B, (∃ x, a = MulAut.conj x * S) → (∃ x, b = MulAut.conj x * S) →
    (∃ x, c = MulAut.conj x * S) → a*a = 1 → b*b = 1 → c*c = 1 →
    InnerConjugate a b ∨ InnerConjugate a c ∨ InnerConjugate b c

/-- Ordinary graph and graph-field involution data. The final clause is the
action of each nonidentity field automorphism on one moved field parameter. -/
structure GraphClassData (F : Type*) [Field F]
    (Φ : Subgroup (MulAut (Projective F))) : Prop where
  two : AtMostTwoClasses (graphReflection F)
  field_class : ∀ f ∈ Φ, f ≠ 1 → ∀ a : MulAut (Projective F),
    (∃ x, a = MulAut.conj x * graphReflection F * f) → a*a = 1 →
      InnerConjugate a (graphReflection F * f)
  field_pin : ∀ f ∈ Φ, f ≠ 1 → ∃ t u : F, t ≠ u ∧
    ∀ o, f (projectivePin .central o t) = projectivePin .central o u

end Doro.D4
