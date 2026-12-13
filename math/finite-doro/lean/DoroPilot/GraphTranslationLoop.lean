import DoroPilot.D4DiagramFrame

/-! # The graph translation loop and its multiplicative equivalence with the Paige loop -/

namespace Doro.D4

/-- A rotation and reflection giving the standard action on the pinned D₄ roots. -/
structure PinnedGraph (F : Type*) [Field F] where
  r : MulAut (Projective F)
  s : MulAut (Projective F)
  rotate_pin : ∀ n o t, r (projectivePin n o t) = projectivePin n.rotate o t
  swap_pin : ∀ n o t, s (projectivePin n o t) = projectivePin n.swap o t

/-- The standard graph action in the elementary matrix model. -/
noncomputable def standardGraph (F : Type*) [Field F] : PinnedGraph F :=
  ⟨graphRotation F, graphReflection F, graphRotation_pin, graphReflection_pin⟩

namespace PinnedGraph

variable {F : Type*} [Field F] (P : PinnedGraph F)

/-- The elements of the projective group of the form g⁻¹σ(g). -/
def Translation := ↥(Set.range fun g : Projective F => g⁻¹ * P.s g)

private theorem equiv_exists :
    ∃ u : Zorn.Paige F ≃ P.Translation, (u 1).val = 1 ∧
      ∀ x y, (u (x*y)).val = (P.r (u x).val)⁻¹ * (u y).val * (P.r (P.r (u x).val))⁻¹ :=
  (graphTranslation_equiv P.r P.s P.rotate_pin P.swap_pin).2

private noncomputable def param : Zorn.Paige F ≃ P.Translation := P.equiv_exists.choose

instance : One P.Translation := ⟨⟨1, 1, by simp⟩⟩

/-- The triality product, computed directly in the projective group. -/
instance : Mul P.Translation where
  mul m n := ⟨(P.r m.val)⁻¹ * n.val * (P.r (P.r m.val))⁻¹, by
    obtain ⟨x, rfl⟩ := P.param.surjective m
    obtain ⟨y, rfl⟩ := P.param.surjective n
    exact (P.equiv_exists.choose_spec.2 x y) ▸ (P.param (x * y)).property⟩

/-- Doro's isomorphism onto the graph translations with their triality product. -/
noncomputable def paigeIso : Zorn.Paige F ≃* P.Translation where
  toEquiv := P.param
  map_mul' x y := Subtype.ext (P.equiv_exists.choose_spec.2 x y)

@[simp] theorem paigeIso_one : P.paigeIso 1 = 1 := Subtype.ext P.equiv_exists.choose_spec.1

/-- The multiplication on this loop is definitionally the group expression. -/
theorem translation_mul_val (m n : P.Translation) :
    (m * n).val = (P.r m.val)⁻¹ * n.val * (P.r (P.r m.val))⁻¹ := rfl

instance translationMoufangLoop : MoufangLoop P.Translation where
  one_mul m := by
    obtain ⟨x, rfl⟩ := P.paigeIso.surjective m
    rw [← P.paigeIso_one, ← map_mul, Loop.one_mul]
  mul_one m := by
    obtain ⟨x, rfl⟩ := P.paigeIso.surjective m
    rw [← P.paigeIso_one, ← map_mul, Loop.mul_one]
  left_bij m := by
    obtain ⟨x, rfl⟩ := P.paigeIso.surjective m
    have bij := P.paigeIso.bijective.comp ((Loop.left_bij x).comp P.paigeIso.symm.bijective)
    simpa only [Function.comp_def, map_mul, MulEquiv.apply_symm_apply] using bij
  right_bij m := by
    obtain ⟨x, rfl⟩ := P.paigeIso.surjective m
    have bij := P.paigeIso.bijective.comp ((Loop.right_bij x).comp P.paigeIso.symm.bijective)
    simpa only [Function.comp_def, map_mul, MulEquiv.apply_symm_apply] using bij
  moufang m n k := by
    obtain ⟨x, rfl⟩ := P.paigeIso.surjective m
    obtain ⟨y, rfl⟩ := P.paigeIso.surjective n
    obtain ⟨z, rfl⟩ := P.paigeIso.surjective k
    simpa only [map_mul] using congrArg P.paigeIso (MoufangLoop.moufang x y z)

end PinnedGraph

end Doro.D4
