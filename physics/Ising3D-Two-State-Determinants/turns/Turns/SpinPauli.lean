import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Module

/-! The six signed Pauli directions and the two eigenprojectors at each ray. -/

noncomputable section

namespace Turns.Spin

open Complex

abbrev Mat := Matrix (Fin 2) (Fin 2) ℂ

/-- Axis and orientation, with `true` for the positive ray. -/
abbrev Ray := Fin 3 × Bool

/-- Positive coordinate generators, in the convention `-i σⱼ`. -/
def axis : Fin 3 → Mat :=
  ![!![0, -I; -I, 0], !![0, -1; 1, 0], !![-I, 0; 0, I]]

def U (u : Ray) : Mat := if u.2 then axis u.1 else -axis u.1

def rev (u : Ray) : Ray := (u.1, !u.2)

@[simp] theorem U_rev (u : Ray) : U (rev u) = -U u := by
  cases u with | mk j b => cases b <;> simp [U, rev]

theorem axis_sq (j : Fin 3) : axis j * axis j = -1 := by
  fin_cases j <;> simp [axis, Matrix.one_fin_two, I_mul_I]

theorem U_sq (u : Ray) : U u * U u = -1 := by
  unfold U
  split <;> simp [axis_sq]

def eig (s : Bool) : ℂ := if s then I else -I

theorem eig_sq (s : Bool) : eig s * eig s = -1 := by
  cases s <;> simp [eig, I_mul_I]

/-- Projector onto the eigenspace of `U u` with eigenvalue `eig s`. -/
def P (u : Ray) (s : Bool) : Mat := (2 : ℂ)⁻¹ • (1 - eig s • U u)

theorem P_sum (u : Ray) : P u true + P u false = 1 := by
  simp only [P, eig, ite_true, Bool.false_eq_true, ite_false]
  module

theorem U_P (u : Ray) (s : Bool) : U u * P u s = eig s • P u s := by
  rw [P, Matrix.mul_smul, mul_sub, mul_one, Matrix.mul_smul, U_sq,
    smul_comm (eig s), smul_sub (eig s), smul_smul (eig s), eig_sq, smul_neg,
    neg_one_smul, sub_neg_eq_add, sub_neg_eq_add, add_comm]

theorem P_U (u : Ray) (s : Bool) : P u s * U u = eig s • P u s := by
  rw [← U_P]
  simp only [P, Matrix.smul_mul, Matrix.mul_smul, mul_sub, sub_mul, mul_one, one_mul]

theorem P_mul (u : Ray) (s r : Bool) :
    P u s * P u r = if s = r then P u s else 0 := by
  change (2 : ℂ)⁻¹ • (1 - eig s • U u) * P u r = _
  rw [Matrix.smul_mul, sub_mul, one_mul, Matrix.smul_mul, U_P, smul_smul]
  cases s <;> cases r <;> simp [eig, I_mul_I, P] <;> module

end Turns.Spin
