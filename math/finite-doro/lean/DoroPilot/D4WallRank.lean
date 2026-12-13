import DoroPilot.D4WallSpin
import DoroPilot.D4RankClasses

/-!
# Involution conjugacy by Witt extension

For the ranks required here the Wall forms are nonsingular symmetric forms
of equal odd dimension and square determinant. Their isometry extends by
Witt's lemma and the extension intertwines the involutions.
-/

namespace Doro.D4

open Module

universe u

variable {F : Type u} [Field F]

/-- Witt's extension statement for the split eight-dimensional quadratic space. -/
def WittExtension (F : Type*) [Field F] : Prop :=
  ∀ (U V : Submodule F (Vector F)) (e : U ≃ₗ[F] V), (∀ z, form (e z).val = form z.val) →
    ∃ g : Vector F ≃ₗ[F] Vector F, (∀ v, form (g v) = form v) ∧ ∀ z, g z.val = (e z).val

/-- The square-determinant case of finite-field classification of symmetric
bilinear forms in dimensions one and three. Odd dimension excludes alternating forms. -/
def OddFormClassification (F : Type u) [Field F] : Prop :=
  ∀ {U V : Type u} [AddCommGroup U] [Module F U] [FiniteDimensional F U]
      [AddCommGroup V] [Module F V] [FiniteDimensional F V]
      (B : LinearMap.BilinForm F U) (C : LinearMap.BilinForm F V),
    B.IsSymm → C.IsSymm → B.Nondegenerate → C.Nondegenerate →
    (finrank F U = 1 ∨ finrank F U = 3) → finrank F U = finrank F V →
    SquareDet B → SquareDet C → Nonempty (B.IsometryEquiv C)

/-- Wall forms of rank one or three in the reflection coset. -/
def WallIsometry (F : Type*) [Field F] : Prop :=
  ∀ x y : elementary F, (x.val * signedSwap F) ^ 2 = 1 → (y.val * signedSwap F) ^ 2 = 1 →
    (rankShift x = 1 ∨ rankShift x = 3) → rankShift x = rankShift y →
    Nonempty ((wallForm (elementary_signedSwap_det x).choose).IsometryEquiv
      (wallForm (elementary_signedSwap_det y).choose))

private theorem linear_square (x : elementary F)
    (hx : (x.val * signedSwap F) ^ 2 = 1) (v : Vector F) :
    (elementary_signedSwap_det x).choose ((elementary_signedSwap_det x).choose v) = v := by
  have e := (elementary_signedSwap_det x).choose_spec.1
  rw [e, e, ← Equiv.Perm.mul_apply, ← pow_two, hx]
  rfl

theorem wallIsometry_of_forms (cl : OddFormClassification F) (sp : WallSpinor F) :
    WallIsometry F := by
  intro x y hx hy hr he
  have ix := (elementary_signedSwap_det x).choose_spec.2.2
  have iy := (elementary_signedSwap_det y).choose_spec.2.2
  exact cl _ _ (wallForm_symm ix (linear_square x hx)) (wallForm_symm iy (linear_square y hy))
    (wallForm_nondegenerate ix) (wallForm_nondegenerate iy) hr he
    (coset_squareDet sp x) (coset_squareDet sp y)

theorem orthogonalRankTable_of_wall (w : WittExtension F) (h : WallIsometry F) :
    OrthogonalRankTable F := by
  intro x y hx hy hr he
  have ix := (elementary_signedSwap_det x).choose_spec.2.2
  have iy := (elementary_signedSwap_det y).choose_spec.2.2
  obtain ⟨e⟩ := h x y hx hy hr he
  have eq (z) : form (e z).val = form z.val := by
    rw [← wallForm_diag iy, ← wallForm_diag ix, e.map_app]
  obtain ⟨g,hg,eg⟩ := w _ _ e.toLinearEquiv eq
  refine ⟨g,hg,?_⟩
  apply mul_inv_eq_iff_eq_mul.mpr
  apply Equiv.ext
  intro v
  have r := wallForm_intertwine ix iy e g hg eg v
  rw [(elementary_signedSwap_det x).choose_spec.1, (elementary_signedSwap_det y).choose_spec.1] at r
  exact r

theorem orthogonalRankTable_of_forms (w : WittExtension F)
    (cl : OddFormClassification F) (sp : WallSpinor F) : OrthogonalRankTable F :=
  orthogonalRankTable_of_wall w (wallIsometry_of_forms cl sp)

end Doro.D4
