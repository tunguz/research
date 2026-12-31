import Turns.Cube
import Turns.SpinPauli
import Turns.CentralizerBasis

/-! # Two generators and their lifts for proper cubic rotations -/

noncomputable section

namespace Turns.Centralizer

open Cube Matrix

/-- A right-handed quarter turn about axis `i`, as a four-cycle on the body diagonals. -/
def quarter (i : Fin 3) : G :=
  Equiv.swap 0 (i + 2).succ * Equiv.swap 0 i.succ * Equiv.swap 0 (i + 1).succ

def Q0 : G := quarter 0
def Q2 : G := quarter 2

theorem Q0_sq : Q0 * Q0 = flip 0 := by decide +kernel
theorem Q2_sq : Q2 * Q2 = flip 2 := by decide +kernel

private lemma quarter_rotate (i : Fin 3) (s : Bool) :
    rotate (quarter i) (i,s) = (i,s) ∧
    rotate (quarter i) (i+1,s) = (i+2,s) ∧
    rotate (quarter i) (i+2,s) = (i+1,!s) := by
  revert i s
  decide +kernel

private theorem six_axes : ∀ p : Equiv.Perm (Fin 3),
    p = axes 1 ∨ p = axes Q0 ∨ p = axes Q2 ∨ p = axes (Q0 * Q2) ∨
    p = axes (Q2 * Q0) ∨ p = axes (Q0 * Q2 * Q0) := by decide +kernel

/-- Two quarter turns generate all six axis permutations. Their squares
generate all four even sign changes. -/
theorem generated {p : G → Prop} (h0 : p Q0) (h2 : p Q2)
    (hm : ∀ g h, p g → p h → p (g * h)) : ∀ g, p g := by
  have hf0 : p (flip 0) := Q0_sq ▸ hm _ _ h0 h0
  have hf2 : p (flip 2) := Q2_sq ▸ hm _ _ h2 h2
  have hf1 : p (flip 1) := by
    have e : flip 2 * flip 0 = flip 1 := flip_mul_next 2
    exact e ▸ hm _ _ hf2 hf0
  have hid : p 1 := flip_sq 0 ▸ hm _ _ hf0 hf0
  intro g
  have lift (w : G) (hw : p w) (he : axes g = axes w) : p g := by
    have h : axes (g * w⁻¹) = 1 := by rw [map_mul, map_inv, he, mul_inv_cancel]
    have hp : p (g * w⁻¹) := by
      rcases (axes_ker _).mp h with h' | ⟨i,h'⟩
      · rw [h']
        exact hid
      rw [h']
      fin_cases i
      · exact hf0
      · exact hf1
      · exact hf2
    simpa using hm _ _ hp hw
  rcases six_axes (axes g) with h | h | h | h | h | h
  · exact lift _ hid h
  · exact lift _ h0 h
  · exact lift _ h2 h
  · exact lift _ (hm _ _ h0 h2) h
  · exact lift _ (hm _ _ h2 h0) h
  · exact lift _ (hm _ _ (hm _ _ h0 h2) h0) h

theorem Q0_flip0 : flip 0 * Q0 * (flip 0)⁻¹ = Q0 := by decide +kernel
theorem Q0_flip2 : flip 2 * Q0 * (flip 2)⁻¹ = Q0⁻¹ := by decide +kernel
theorem Q2_flip0 : flip 0 * Q2 * (flip 0)⁻¹ = Q2⁻¹ := by decide +kernel
theorem Q2_flip2 : flip 2 * Q2 * (flip 2)⁻¹ = Q2 := by decide +kernel

private theorem quarter_det (i : Fin 3) : (1 + Spin.axis i).det = 2 := by
  fin_cases i <;> simp [Spin.axis, Matrix.one_fin_two, det_fin_two, Complex.I_mul_I,
    one_add_one_eq_two]
  linear_combination -Complex.I_mul_I

/-- A spin lift of the right-handed quarter turn. -/
def quarterLift (i : Fin 3) : GL₂ :=
  GeneralLinearGroup.mkOfDetNeZero (1 + Spin.axis i) (by rw [quarter_det]; exact two_ne_zero)

@[simp] theorem quarterLift_val (i : Fin 3) :
    (quarterLift i : Mat) = 1 + Spin.axis i := rfl

theorem quarterLift_sq (i : Fin 3) :
    (quarterLift i : Mat) * (quarterLift i : Mat) = (2 : ℂ) • Spin.axis i := by
  rw [quarterLift_val, add_mul, one_mul, mul_add, mul_one, Spin.axis_sq]
  module

private theorem axis_prod (i : Fin 3) :
    Spin.axis i * Spin.axis (i+1) = Spin.axis (i+2) ∧
    Spin.axis i * Spin.axis (i+2) = -Spin.axis (i+1) ∧
    Spin.axis (i+2) * Spin.axis i = Spin.axis (i+1) ∧
    Spin.axis (i+1) * Spin.axis i = -Spin.axis (i+2) := by
  fin_cases i <;> simp [Spin.axis, Complex.I_mul_I]

theorem quarterLift_rotate (i : Fin 3) (u : Ray) :
    (quarterLift i : Mat) * Spin.U u = Spin.U (rotate (quarter i) u) * (quarterLift i : Mat) := by
  rcases u with ⟨j,s⟩
  obtain ⟨h0, h1, h2⟩ := quarter_rotate i s
  obtain ⟨ha, hb, hc, hd⟩ := axis_prod i
  have h : ∀ i j : Fin 3, j = i ∨ j = i+1 ∨ j = i+2 := by decide
  rcases h i j with rfl | rfl | rfl <;>
    first | rw [h0] | rw [h1] | rw [h2]
  all_goals
    cases s <;> simp [Spin.U, add_mul, mul_add, ha, hb, hc, hd, add_comm]

theorem lift_Q0 : ∃ R : GL₂, ∀ u : Ray,
    (R : Mat) * Spin.U u = Spin.U (rotate Q0 u) * (R : Mat) :=
  ⟨quarterLift 0, quarterLift_rotate 0⟩

theorem lift_Q2 : ∃ R : GL₂, ∀ u : Ray,
    (R : Mat) * Spin.U u = Spin.U (rotate Q2 u) * (R : Mat) :=
  ⟨quarterLift 2, quarterLift_rotate 2⟩

end Turns.Centralizer
