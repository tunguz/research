import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! # Simultaneous normal forms for two-state blocks -/

noncomputable section

namespace Turns.Centralizer

abbrev Mat := Matrix (Fin 2) (Fin 2) ℂ
abbrev GL₂ := Matˣ

/-- Change the basis of the two internal states. -/
def inBasis (P : GL₂) (X : Mat) : Mat := ↑P⁻¹ * X * ↑P

/-- A diagonal block. -/
def D (a b : ℂ) : Mat := !![a, 0; 0, b]

/-- An upper triangular block with equal diagonal entries. -/
def J (a b : ℂ) : Mat := !![a, b; 0, a]

private def NormalForm (X : Mat) : Prop :=
  (∃ (P : GL₂) (a b : ℂ), a ≠ b ∧ X * ↑P = ↑P * D a b) ∨
  (∃ (P : GL₂) (a : ℂ), X * ↑P = ↑P * J a 1)

/-- With a nonzero superdiagonal normalized to one, the only remaining choice is
whether the two eigenvalues coincide. -/
private theorem normal_of_upper {X : Mat} (P : GL₂) (a b : ℂ)
    (h : X * ↑P = ↑P * !![a, 1; 0, b]) : NormalForm X := by
  by_cases hab : a = b
  · subst b
    exact .inr ⟨P, a, h⟩
  have hdet : (!![1, 1; 0, b - a] : Mat).det ≠ 0 := by
    simpa [Matrix.det_fin_two] using sub_ne_zero.mpr (Ne.symm hab)
  let Q : GL₂ := Matrix.GeneralLinearGroup.mkOfDetNeZero _ hdet
  have hQ : !![a, 1; 0, b] * (↑Q : Mat) = (↑Q : Mat) * D a b := by
    change !![a, 1; 0, b] * !![1, 1; 0, b - a] = !![1, 1; 0, b - a] * D a b
    ext i j
    fin_cases i <;> fin_cases j <;> simp [D, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  refine .inl ⟨P * Q, a, b, hab, ?_⟩
  rw [Units.val_mul, ← mul_assoc, h, mul_assoc, hQ, mul_assoc]

private theorem normal_entries (a b c d : ℂ)
    (h : (!![a, b; c, d] : Mat) ∉ Set.range (Matrix.scalar (Fin 2))) :
    NormalForm !![a, b; c, d] := by
  by_cases hb : b = 0
  · subst b
    by_cases hc : c = 0
    · subst c
      have had : a ≠ d := by
        rintro rfl
        apply h
        refine ⟨a, ?_⟩
        ext i j
        fin_cases i <;> fin_cases j <;> simp [Matrix.scalar_apply]
      exact .inl ⟨1, a, d, had, by simp [D]⟩
    have hdet : (!![0, 1; c, 0] : Mat).det ≠ 0 := by
      simpa [Matrix.det_fin_two] using hc
    apply normal_of_upper (Matrix.GeneralLinearGroup.mkOfDetNeZero _ hdet) d a
    change !![a, 0; c, d] * !![0, 1; c, 0] = !![0, 1; c, 0] * !![d, 1; 0, a]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    ring
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq ((a - d) ^ 2 + 4 * b * c) zero_lt_two
  let u := (a + d + s) / 2
  have hdet : (!![b, 0; u - a, 1] : Mat).det ≠ 0 := by
    simpa [Matrix.det_fin_two] using hb
  apply normal_of_upper (Matrix.GeneralLinearGroup.mkOfDetNeZero _ hdet) u (a + d - u)
  change !![a, b; c, d] * !![b, 0; u - a, 1] = !![b, 0; u - a, 1] * !![u, 1; 0, a+d-u]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · ring
  · unfold u
    linear_combination -(1 / 4) * hs

private theorem normal {X : Mat} (h : X ∉ Set.range (Matrix.scalar (Fin 2))) :
    NormalForm X := by
  have he : X = !![X 0 0, X 0 1; X 1 0, X 1 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [he] at h ⊢
  exact normal_entries _ _ _ _ h

private theorem commutes_in_basis {X Y Z : Mat} {P : GL₂}
    (h : X * ↑P = ↑P * Z) (hc : X * Y = Y * X) :
    Z * inBasis P Y = inBasis P Y * Z := by
  have h' : Z * (↑P⁻¹ : Mat) = (↑P⁻¹ : Mat) * X := by
    calc
      _ = (↑P⁻¹ : Mat) * (↑P * Z) * ↑P⁻¹ := by rw [Units.inv_mul_cancel_left]
      _ = _ := by rw [← h, ← mul_assoc, Units.mul_inv_cancel_right]
  unfold inBasis
  rw [← mul_assoc, ← mul_assoc, h', mul_assoc _ X Y, hc, ← mul_assoc, mul_assoc, h]
  simp only [mul_assoc]

/-- A matrix commuting with a diagonal matrix with distinct entries is diagonal. -/
theorem commutes_D {a b : ℂ} {Y : Mat}
    (hne : a ≠ b) (h : D a b * Y = Y * D a b) : ∃ u v, Y = D u v := by
  have h01 := congrArg (fun T : Mat => T 0 1) h
  have h10 := congrArg (fun T : Mat => T 1 0) h
  simp [D, Matrix.mul_apply, Fin.sum_univ_two] at h01 h10
  have e01 : Y 0 1 = 0 := (mul_eq_mul_right_iff.mp (h01.trans (mul_comm _ _))).resolve_left hne
  have e10 : Y 1 0 = 0 := (mul_eq_mul_right_iff.mp (h10.trans (mul_comm _ _))).resolve_left hne.symm
  refine ⟨Y 0 0, Y 1 1, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [D, e01, e10]

private theorem commutes_J {a : ℂ} {Y : Mat}
    (h : J a 1 * Y = Y * J a 1) : ∃ u v, Y = J u v := by
  have h00 := congrArg (fun T : Mat => T 0 0) h
  have h01 := congrArg (fun T : Mat => T 0 1) h
  simp [J, Matrix.mul_apply, Fin.sum_univ_two] at h00 h01
  have e10 : Y 1 0 = 0 := by linear_combination h00
  have e11 : Y 1 1 = Y 0 0 := by linear_combination h01
  refine ⟨Y 0 0, Y 0 1, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [J, e10, e11]

/-- Any family of two-by-two complex matrices commuting with one nonscalar
matrix lies in a common copy of the diagonal algebra or the dual numbers. -/
theorem simultaneous_normal_form {ι : Type*} {B : ι → Mat}
    (h : ∃ X : Mat, X ∉ Set.range (Matrix.scalar (Fin 2)) ∧ ∀ i, X * B i = B i * X) :
    ∃ P : GL₂, (∀ i, ∃ a b, inBasis P (B i) = D a b) ∨
      (∀ i, ∃ a b, inBasis P (B i) = J a b) := by
  obtain ⟨X, hX, hB⟩ := h
  rcases normal hX with ⟨P, a, b, hne, hP⟩ | ⟨P, a, hP⟩
  · exact ⟨P, .inl fun i => commutes_D hne (commutes_in_basis hP (hB i))⟩
  · exact ⟨P, .inr fun i => commutes_J (commutes_in_basis hP (hB i))⟩

end Turns.Centralizer
