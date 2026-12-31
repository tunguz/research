import Turns.CentralizerBasis
import Turns.SpinPauli

/-! # The first axis of a projective Klein four group -/

noncomputable section

namespace Turns.Centralizer

open Matrix
open scoped MatrixGroups

/-- Invertible lifts of the three Pauli directions in the convention `-i σⱼ`. -/
def pauli (i : Fin 3) : GL₂ :=
  ⟨Spin.axis i, -Spin.axis i, by rw [mul_neg, Spin.axis_sq, neg_neg],
    by rw [neg_mul, Spin.axis_sq, neg_neg]⟩

/-- Two invertible matrices have the same projective class exactly when they
differ by multiplication by a nonzero scalar. -/
theorem mk_iff {A B : GL₂} :
    ProjGenLinGroup.mk A = ProjGenLinGroup.mk B ↔
      ∃ c : ℂ, c ≠ 0 ∧ (A : Mat) = c • (B : Mat) := by
  rw [eq_comm, ProjGenLinGroup.mk_eq_mk_iff]
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨u, u.ne_zero, ?_⟩
    rw [← hu, Units.val_mul, GeneralLinearGroup.coe_scalar, Matrix.scalar_apply,
      ← Matrix.smul_one_eq_diagonal, Matrix.mul_smul, mul_one]
  · rintro ⟨c, hc, h⟩
    refine ⟨Units.mk0 c hc, Units.ext ?_⟩
    rw [Units.val_mul, GeneralLinearGroup.coe_scalar, Matrix.scalar_apply,
      ← Matrix.smul_one_eq_diagonal, Matrix.mul_smul, mul_one]
    exact h.symm

/-- A nontrivial projective involution already in the simultaneous normal form
is the projective class of the third Pauli generator. -/
theorem diagonal_involution {A : GL₂}
    (hn : ProjGenLinGroup.mk A ≠ 1)
    (hs : ProjGenLinGroup.mk A * ProjGenLinGroup.mk A = 1)
    (h : (∃ x y, (A : Mat) = D x y) ∨ (∃ x y, (A : Mat) = J x y)) :
    ProjGenLinGroup.mk A = ProjGenLinGroup.mk (pauli 2) := by
  rw [← map_mul, ← ProjGenLinGroup.mk_one, mk_iff] at hs
  obtain ⟨c, hc, he⟩ := hs
  rw [Units.val_mul, Units.val_one] at he
  have h00 := congrArg (fun Z : Mat => Z 0 0) he
  have h11 := congrArg (fun Z : Mat => Z 1 1) he
  have h01 := congrArg (fun Z : Mat => Z 0 1) he
  rw [Ne, ← ProjGenLinGroup.mk_one, mk_iff] at hn
  rcases h with ⟨x, y, hxy⟩ | ⟨x, y, hxy⟩
  · simp [hxy, D, Matrix.mul_apply, Fin.sum_univ_two] at h00 h11
    have hx : x ≠ 0 := fun hx => hc (by rw [← h00, hx, zero_mul])
    have hsq : x ^ 2 = y ^ 2 := by rw [sq, sq, h00, h11]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hsame | hopp
    · subst y
      exfalso
      refine hn ⟨x, hx, ?_⟩
      rw [hxy, Units.val_one]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [D]
    refine mk_iff.mpr ⟨x * Complex.I, mul_ne_zero hx Complex.I_ne_zero, ?_⟩
    rw [hxy, show y = -x by rw [hopp, neg_neg]]
    change D x (-x) = (x * Complex.I) • Spin.axis 2
    ext i j
    fin_cases i <;> fin_cases j <;> simp [D, Spin.axis, mul_assoc, Complex.I_mul_I]
  · simp [hxy, J, Matrix.mul_apply, Fin.sum_univ_two] at h00 h01
    have hx : x ≠ 0 := fun hx => hc (by rw [← h00, hx, zero_mul])
    have hy : y = 0 := by
      rw [mul_comm y x, add_self_eq_zero, mul_eq_zero] at h01
      exact h01.resolve_left hx
    subst y
    exfalso
    refine hn ⟨x, hx, ?_⟩
    rw [hxy, Units.val_one]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [J]

/-- Every nontrivial projective involution has a basis in which it is the
projective class of the third Pauli generator. -/
theorem first_axis {a : PGL(2, ℂ)} (hna : a ≠ 1) (ha : a * a = 1) :
    ∃ P : GL₂, ProjGenLinGroup.mk P⁻¹ * a * ProjGenLinGroup.mk P =
      ProjGenLinGroup.mk (pauli 2) := by
  obtain ⟨A, rfl⟩ := ProjGenLinGroup.mk_surjective a
  have hns : (A : Mat) ∉ Set.range (Matrix.scalar (Fin 2)) := by
    rwa [Ne, ProjGenLinGroup.mk_eq_one, GeneralLinearGroup.mem_center_iff_val_mem_range_scalar] at hna
  obtain ⟨P, hP⟩ :=
    simultaneous_normal_form (B := fun _ : Unit => (A : Mat)) ⟨A, hns, fun _ => rfl⟩
  refine ⟨P, ?_⟩
  rw [← map_mul, ← map_mul]
  apply diagonal_involution
  · rw [Ne, map_mul, map_mul, map_inv, mul_assoc, inv_mul_eq_one, eq_comm, mul_eq_right]
    exact hna
  · simp only [map_mul, map_inv, mul_assoc, mul_inv_cancel_left]
    rw [← mul_assoc (ProjGenLinGroup.mk A), ha, one_mul, inv_mul_cancel]
  · exact hP.imp (fun h => h ()) (fun h => h ())

end Turns.Centralizer
