import Turns.ReversalFirstAlgebra
import Turns.CycleTransform

/-!
# The normalized first-pole transfer

Both diagonal and off-diagonal entries of the common blocks may be nonzero.
The sign contraction works at all phase parameters satisfying the indicated
denominator conditions. Its final small matrix has the same eight-parameter
shape as the original coupling.
-/

noncomputable section
namespace Turns.ReversalFirst
open Matrix CyclicAlgebra CyclicRays CyclicReduction

section
variable {F : Type*} [Field F]

/-- Recover all twelve ray and state indices after the axis contraction. -/
theorem transfer_uniform (δ : F) (A B C : Walk.Mat F) (hK : A - C = !![1,0;0,δ])
    (r s : Walk.Ray) (l m : Fin 2) :
    transfer (straight δ) (couple C B) (stateIndex (r,l)) (stateIndex (s,m)) =
      Walk.rule A C (fun _ _ => B) r s l m := by
  rw [sub_eq_iff_eq_add.mp hK]
  rcases r with ⟨i,p⟩
  rcases s with ⟨j,q⟩
  by_cases h : i = j
  · subst j
    cases p <;> cases q <;> fin_cases l <;> fin_cases m <;>
      simp [transfer, straight, couple, stateIndex, Walk.rule, Walk.rev]
  · fin_cases l <;> fin_cases m <;>
      simp [transfer, straight, couple, D_apply, stateIndex, Walk.rule, Walk.rev, h]

theorem signedDet_uniform (w : Walk.Ray → F) (δ : F) (A B C : Walk.Mat F)
    (hK : A - C = !![1,0;0,δ]) :
    signedDet w (Walk.rule A C (fun _ _ => B)) =
    det (1 - diagonal (liftWeight w) * transfer (straight δ) (couple C B)) := by
  rw [← det_submatrix_equiv_self stateIndex]
  unfold signedDet
  congr 1
  ext ⟨r,l⟩ ⟨s,m⟩
  rw [Matrix.submatrix_apply, Matrix.sub_apply, Matrix.sub_apply, diagonal_mul,
    transfer_uniform δ A B C hK, Matrix.one_apply, Matrix.one_apply]
  simp only [Equiv.apply_eq_iff_eq]
  fin_cases l <;> rfl

/-- All extracted factors, with the left side in the original ray order. -/
theorem signedDet_factorization (t δ : F) (A B C : Walk.Mat F)
    (hK : A - C = !![1,0;0,δ]) (z : Axis → F)
    (hz : ∀ i, z i ≠ 0) (hδ : δ ≠ 1)
    (h₁ : ∀ i, denom 1 (Z t (z i)) (t ^ 2) ≠ 0)
    (h₂ : ∀ i, denom δ (Z t (z i)) (t ^ 2) ≠ 0)
    (hu : IsUnit (1 - U₀ (2 / (1 - δ)) * couple C B).det) :
    signedDet (fun r => t * (if r.2 then z r.1 else (z r.1)⁻¹))
        (Walk.rule A C (fun _ _ => B)) =
      ((∏ i, denom 1 (Z t (z i)) (t ^ 2)) * (∏ i, denom δ (Z t (z i)) (t ^ 2))) *
        (det (1 - weights (fun i => G (Z t (z i)) (t ^ 2)) (fun i => V δ (Z t (z i)) (t ^ 2)) *
            transform (U₀ (2 / (1 - δ))) (couple C B)) *
          det (1 - U₀ (2 / (1 - δ)) * couple C B)) := by
  have hw : liftWeight (fun r => t * (if r.2 then z r.1 else (z r.1)⁻¹)) = weight t z := by
    funext p
    rcases p with ⟨i | i, s⟩ <;> rfl
  rw [signedDet_uniform _ δ A B C hK, hw, det_transformed t δ z _ hz hδ h₁ h₂ hu]

end

variable {F : Type*} [NormedField F] [IsUltrametricDist F]

theorem exists_transform {δ : F} {B C : Walk.Mat F}
    (hδ : ‖δ‖ < 1) (hs : ∀ i j, ‖B i j‖ < 1 ∧ ‖C i j‖ < 1) :
    IsUnit (1 - U₀ (2 / (1 - δ)) * couple C B).det ∧
      ∃ x : Parameters F, x.δ = δ ∧
        transform (U₀ (2 / (1 - δ))) (couple C B) = x.block ∧ x.Small := by
  have hu : ∀ i j, ‖U₀ (2 / (1-δ)) i j‖ ≤ 1 := by
    rintro (i|i) (j|j) <;> simp [U₀,Matrix.one_apply] <;>
      split_ifs <;> simp
    simpa using bounded_h₀ hδ
  have ha : ∀ i j, ‖couple C B i j‖ < 1 := by
    rintro (i|i) (j|j) <;> simp [couple,D_apply] <;>
      split <;> first | exact (hs _ _).1 | exact (hs _ _).2
  obtain ⟨hi,ht⟩ := transform_small hu ha
  obtain ⟨J,L,hJL⟩ := transform_couple _ _ _ hi
  rw [hJL] at ht
  have hall : (‖J 0 0‖ < 1 ∧ ‖L 0 0‖ < 1) ∧ (‖J 0 1‖ < 1 ∧ ‖L 0 1‖ < 1) ∧
      (‖J 1 0‖ < 1 ∧ ‖L 1 0‖ < 1) ∧ (‖J 1 1‖ < 1 ∧ ‖L 1 1‖ < 1) := by
    simpa [couple,D_apply] using And.intro
      (And.intro (ht (.inl 0) (.inl 0)) (ht (.inl 0) (.inl 1)))
      (And.intro (And.intro (ht (.inl 0) (.inr 0)) (ht (.inl 0) (.inr 1)))
        (And.intro (And.intro (ht (.inr 0) (.inl 0)) (ht (.inr 0) (.inl 1)))
          (And.intro (ht (.inr 0) (.inr 0)) (ht (.inr 0) (.inr 1)))))
  obtain ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩,⟨h₅,h₆⟩,⟨h₇,h₈⟩⟩ := hall
  exact ⟨hi, ⟨J 0 0,L 0 0,L 0 1,L 1 0,J 0 1,J 1 0,J 1 1,L 1 1,δ⟩, rfl, hJL,
    h₁,h₂,h₄,h₆,h₃,h₅,h₇,h₈,hδ⟩

end Turns.ReversalFirst
