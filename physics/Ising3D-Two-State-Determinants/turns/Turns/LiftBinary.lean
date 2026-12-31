import Mathlib.LinearAlgebra.Matrix.Block
import Turns.Binary
import Turns.BinaryEntries
import Turns.LiftDominance

/-! # Integral and logarithmic Jacobians at the two binary points -/

namespace Turns.Lift

open MvPolynomial

/-- The binary block entries in order 00, 01, 10, 11 for each of the 24 turns. -/
def seed (block : ℕ → ℕ) (j : Fin 96) : ZMod 2 :=
  Binary.bit (block (j.val / 4)) (j.val % 4)

/-- The 36 selected coordinates in the full list of 96 variables. -/
def column74 : Fin 36 → Fin 96 := Binary.evenColumn ∘ Binary.column74

variable {n : ℕ}

/-- The coefficient identity ∂U = U ∂L at the selected entries. -/
def JacobianIdentity (F : Fin n → MvPolynomial (Fin 96) ℤ) (e : Fin n → Fin 96)
    (block : ℕ → ℕ) (U : ℕ → ZMod 2) : Prop :=
  ∀ i j : Fin n, aeval (seed block) (pderiv (e j) (F i)) =
    ∑ k : Fin n, (if k ≤ i then U (2 * (i.val - k.val)) else 0) *
      Binary.entry block k.val (e j)

/-- A unit series acts by a lower triangular matrix with diagonal entries one. -/
theorem det_convolution {R : Type*} [CommRing R] (U : ℕ → R) (hU : U 0 = 1)
    (A B : Matrix (Fin n) (Fin n) R)
    (h : ∀ i j, A i j = ∑ k, (if k ≤ i then U (2 * (i.val - k.val)) else 0) * B k j) :
    A.det = B.det := by
  let T : Matrix (Fin n) (Fin n) R :=
    Matrix.of fun i k => if k ≤ i then U (2 * (i.val - k.val)) else 0
  have ht : T.IsLowerTriangular := by
    intro i k hik
    exact ite_eq_right (not_le.mpr (show i < k from hik))
  have hdet : T.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular T ht]
    simp [T, hU]
  have heq : A = T * B := by
    ext i j
    rw [Matrix.mul_apply]
    exact h i j
  rw [heq, Matrix.det_mul, hdet, one_mul]

theorem JacobianIdentity.det_eq {F : Fin n → MvPolynomial (Fin 96) ℤ}
    {e : Fin n → Fin 96} {block : ℕ → ℕ} {U : ℕ → ZMod 2}
    (h : JacobianIdentity F e block U) (hU : U 0 = 1) :
    (Matrix.of fun i j => aeval (seed block) (pderiv (e j) (F i))).det =
    (Matrix.of fun (i j : Fin n) => Binary.entry block i.val (e j)).det :=
  det_convolution U hU _ _ h

/-- Any smooth solution has full Jacobian rank with all 96 columns retained. -/
theorem rank_of_minor {K : Type*} [Field K] (F : Fin n → MvPolynomial (Fin 96) ℤ)
    (e : Fin n → Fin 96) (x : Fin 96 → K)
    (h : (Matrix.of fun i j => aeval x (pderiv (e j) (F i))).det ≠ 0) :
    (Matrix.of fun i j => aeval x (pderiv j (F i))).rank = n := by
  let A := Matrix.of fun i j => aeval x (pderiv j (F i))
  have hdet : (A.submatrix id e).det ≠ 0 := h
  apply le_antisymm
  · simpa using Matrix.rank_le_card_height A
  · simpa [Matrix.rank_of_det_ne_zero hdet] using Matrix.rank_submatrix_le A id e

end Turns.Lift
