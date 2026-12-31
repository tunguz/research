import Turns.CentralizerRoots
import Turns.Cube

/-! # Simultaneous projective normalization of the Klein subgroup

Once one half-turn is diagonalized, a second one must exchange its lines.
A diagonal rescaling normalizes that exchange while preserving the first axis.
-/

noncomputable section

namespace Turns.Centralizer

open Matrix Complex Cube
open scoped MatrixGroups

private theorem exchange_lines {X : GL₂}
    (hc : ProjGenLinGroup.mk X * ProjGenLinGroup.mk (pauli 2) =
      ProjGenLinGroup.mk (pauli 2) * ProjGenLinGroup.mk X)
    (hnd : ¬ ((X : Mat) 0 1 = 0 ∧ (X : Mat) 1 0 = 0)) :
    (X : Mat) 0 0 = 0 ∧ (X : Mat) 1 1 = 0 := by
  rw [← map_mul, ← map_mul, mk_iff] at hc
  obtain ⟨c, _, he⟩ := hc
  have h1 : c ≠ 1 := by
    rintro rfl
    rw [one_smul, Units.val_mul, Units.val_mul] at he
    have hne : -I ≠ I := neg_ne_self.mpr I_ne_zero
    obtain ⟨a,b,heq⟩ := commutes_D hne (Y := (X : Mat)) he.symm
    exact hnd (by simp [heq, D])
  change (X : Mat) * D (-I) I = c • (D (-I) I * (X : Mat)) at he
  have h00 := congrArg (fun M : Mat => M 0 0) he
  have h11 := congrArg (fun M : Mat => M 1 1) he
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_two, D,
    Matrix.of_apply, cons_val_zero, cons_val_one] at h00 h11
  constructor
  · apply mul_left_cancel₀ (mul_ne_zero (sub_ne_zero.mpr h1) I_ne_zero)
    linear_combination h00
  · apply mul_left_cancel₀ (mul_ne_zero (sub_ne_zero.mpr h1) I_ne_zero)
    linear_combination -h11

private theorem rescale_exchange {X : GL₂}
    (hx : (X : Mat) 0 0 = 0 ∧ (X : Mat) 1 1 = 0) :
    ∃ Q : GL₂,
      ProjGenLinGroup.mk Q⁻¹ * ProjGenLinGroup.mk (pauli 2) * ProjGenLinGroup.mk Q =
        ProjGenLinGroup.mk (pauli 2) ∧
      ProjGenLinGroup.mk Q⁻¹ * ProjGenLinGroup.mk X * ProjGenLinGroup.mk Q =
        ProjGenLinGroup.mk (pauli 0) := by
  have hn := GeneralLinearGroup.det_ne_zero X
  simp [det_fin_two, hx.1] at hn
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq ((X : Mat) 0 1 / (X : Mat) 1 0) zero_lt_two
  have ht0 : t ≠ 0 := by
    intro hh
    apply div_ne_zero hn.1 hn.2
    rw [← ht, hh, sq, zero_mul]
  have ht' : t ^ 2 * (X : Mat) 1 0 = (X : Mat) 0 1 := (eq_div_iff hn.2).mp ht
  have hd : (D t 1).det ≠ 0 := by simpa [D, det_fin_two] using ht0
  let Q : GL₂ := GeneralLinearGroup.mkOfDetNeZero _ hd
  have hQ : (Q : Mat) = D t 1 := rfl
  refine ⟨Q, ?_, ?_⟩
  · rw [map_inv, mul_assoc, inv_mul_eq_iff_eq_mul, ← map_mul, ← map_mul]
    apply congrArg ProjGenLinGroup.mk
    apply Units.ext
    rw [Units.val_mul, Units.val_mul, hQ]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [D, pauli, Spin.axis, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
  · rw [map_inv, mul_assoc, inv_mul_eq_iff_eq_mul, ← map_mul, ← map_mul, mk_iff]
    refine ⟨I * (X : Mat) 1 0 * t, mul_ne_zero (mul_ne_zero I_ne_zero hn.2) ht0, ?_⟩
    rw [Units.val_mul, Units.val_mul, hQ]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [D, pauli, Spin.axis, Matrix.mul_apply, Fin.sum_univ_two, hx.1, hx.2]
    · linear_combination -ht' + (t ^ 2 * (X : Mat) 1 0) * I_sq
    · linear_combination (t * (X : Mat) 1 0) * I_sq

/-- Change the internal basis of a projective action. -/
def change (P : GL₂) (ρ : G →* PGL(2, ℂ)) : G →* PGL(2, ℂ) :=
  (MulAut.conj (ProjGenLinGroup.mk P⁻¹)).toMonoidHom.comp ρ

theorem change_apply (P : GL₂) (ρ : G →* PGL(2, ℂ)) (g : G) :
    change P ρ g = ProjGenLinGroup.mk P⁻¹ * ρ g * ProjGenLinGroup.mk P := by
  change MulAut.conj (ProjGenLinGroup.mk P⁻¹) (ρ g) = _
  rw [MulAut.conj_apply, ← map_inv, inv_inv]

theorem change_mul (P Q : GL₂) (ρ : G →* PGL(2, ℂ)) :
    change (P * Q) ρ = change Q (change P ρ) := by
  ext g
  simp only [change_apply, _root_.mul_inv_rev, map_mul, mul_assoc]

private theorem second_axis {ρ : G →* PGL(2, ℂ)} (hinj : Function.Injective ρ)
    (hfirst : ρ (flip 2) = ProjGenLinGroup.mk (pauli 2)) :
    ∃ Q : GL₂, change Q ρ (flip 2) = ProjGenLinGroup.mk (pauli 2) ∧
      change Q ρ (flip 0) = ProjGenLinGroup.mk (pauli 0) := by
  obtain ⟨X, hX⟩ := ProjGenLinGroup.mk_surjective (ρ (flip 0))
  have hc : ProjGenLinGroup.mk X * ProjGenLinGroup.mk (pauli 2) =
      ProjGenLinGroup.mk (pauli 2) * ProjGenLinGroup.mk X := by
    rw [hX, ← hfirst, ← map_mul, ← map_mul]
    exact congrArg ρ (by decide +kernel)
  have hnd : ¬ ((X : Mat) 0 1 = 0 ∧ (X : Mat) 1 0 = 0) := by
    rintro ⟨h₁, h₂⟩
    have hs : ProjGenLinGroup.mk X * ProjGenLinGroup.mk X = 1 := by
      rw [hX, ← map_mul, flip_sq, map_one]
    rcases diagonal_projective_involution h₁ h₂ hs with h | h
    · exact flip_ne_one 0 (hinj (hX.symm.trans (h.trans (map_one ρ).symm)))
    · exact (show flip 0 ≠ flip 2 by decide +kernel)
        (hinj (hX.symm.trans (h.trans hfirst.symm)))
  obtain ⟨Q, hQ, hQ'⟩ := rescale_exchange (exchange_lines hc hnd)
  exact ⟨Q, by rw [change_apply, hfirst, hQ], by rw [change_apply, ← hX, hQ']⟩

/-- One common basis realizes the three half-turns as projective Pauli matrices. -/
theorem klein_basis {ρ : G →* PGL(2, ℂ)} (hinj : Function.Injective ρ) :
    ∃ P : GL₂, ∀ i : Fin 3, change P ρ (flip i) = ProjGenLinGroup.mk (pauli i) := by
  have hn : ρ (flip 2) ≠ 1 := fun h => flip_ne_one 2 (hinj (h.trans (map_one ρ).symm))
  have hs : ρ (flip 2) * ρ (flip 2) = 1 := by rw [← map_mul, flip_sq, map_one]
  obtain ⟨P, hP⟩ := first_axis hn hs
  have hinj' : Function.Injective (change P ρ) :=
    (MulAut.conj (ProjGenLinGroup.mk P⁻¹)).injective.comp hinj
  obtain ⟨Q, h2, h0⟩ := second_axis hinj' (by rw [change_apply, hP])
  refine ⟨P * Q, fun i => ?_⟩
  rw [change_mul]
  fin_cases i
  · exact h0
  · have he : flip 2 * flip 0 = flip 1 := flip_mul_next 2
    have hp : pauli 2 * pauli 0 = pauli 1 := by
      apply Units.ext
      change Spin.axis 2 * Spin.axis 0 = Spin.axis 1
      simp [Spin.axis, I_mul_I]
    change change Q (change P ρ) (flip 1) = ProjGenLinGroup.mk (pauli 1)
    rw [← he, map_mul, h2, h0, ← map_mul, hp]
  · exact h2

end Turns.Centralizer
