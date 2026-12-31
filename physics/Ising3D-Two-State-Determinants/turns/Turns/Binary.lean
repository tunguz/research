import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Algebra.Field.ZMod
import Turns.BinaryData

/-!
# Nonsingular binary minors for independent directed turns

`rows74` and `rows148` are the input tables produced by the walk recurrences
in `research/directional_turns`. This file proves the rank claims for these
tables. Its certificate is a left inverse of each selected square submatrix.
All bits of the products are checked in the kernel. The independent proof
that both tables come from the stated Laurent matrices is in
`Turns.BinaryJacobian`.
-/

namespace Turns.Binary

variable {n m : ℕ}

/-- Column zero is the low bit of each row. -/
def bit (row j : ℕ) : ZMod 2 := if row.testBit j then 1 else 0

/-- Read a packed table as a rectangular matrix over the binary field. -/
def matrix (m : ℕ) (rows : Vector ℕ n) : Matrix (Fin n) (Fin m) (ZMod 2) :=
  Matrix.of fun i j => bit rows[i] j.val

theorem bit_xor (u v j : ℕ) : bit (u ^^^ v) j = bit u j + bit v j := by
  unfold bit
  rw [Nat.testBit_xor]
  cases u.testBit j <;> cases v.testBit j <;> decide

def combine (mask : ℕ) : (k : ℕ) → (Fin k → ℕ) → ℕ
  | 0, _ => 0
  | k+1, r => combine mask k (fun i => r i.castSucc) ^^^
      (if mask.testBit k then r (Fin.last k) else 0)

private theorem bit_combine (mask j : ℕ) (r : Fin n → ℕ) :
    bit (combine mask n r) j = ∑ i, bit mask i.val * bit (r i) j := by
  induction n with
  | zero => simp [combine, bit]
  | succ k ih =>
    rw [combine, bit_xor, ih, Fin.sum_univ_castSucc]
    congr 1
    simp only [bit, Fin.val_last]
    by_cases h : mask.testBit k = true <;> simp [h]

/-- If the selected output bits give the identity, then the supplied inverse
is a left inverse in the ordinary matrix ring. -/
theorem check (rows inv : Vector ℕ n) (e : Fin n → Fin m)
    (h : ∀ i j : Fin n,
      (combine inv[i] n (fun k => rows[k])).testBit (e j).val = decide (i = j)) :
    matrix n inv * (matrix m rows).submatrix id e = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  change (∑ k : Fin n, bit inv[i] k.val * bit rows[k] (e j).val) = _
  rw [← bit_combine inv[i] (e j).val (fun k => rows[k])]
  unfold bit
  rw [h i j]
  simp

theorem det_ne_zero {A B : Matrix (Fin n) (Fin n) (ZMod 2)} (h : B * A = 1) :
    A.det ≠ 0 := by
  have hd := congrArg Matrix.det h
  rw [Matrix.det_mul, Matrix.det_one] at hd
  intro hz
  simp [hz] at hd

private theorem rank_eq (A : Matrix (Fin n) (Fin m) (ZMod 2)) (e : Fin n → Fin m)
    (h : (A.submatrix id e).det ≠ 0) : A.rank = n := by
  apply le_antisymm
  · simpa using Matrix.rank_le_card_height A
  · simpa [Matrix.rank_of_det_ne_zero h] using Matrix.rank_submatrix_le A id e

/-- The seed uses columns 0 through 36 with column 32 omitted. -/
def column74 (i : Fin 36) : Fin 48 :=
  ⟨if i.val < 32 then i.val else i.val + 1, by split <;> omega⟩

def table74 := matrix 48 rows74

def minor74 := table74.submatrix id column74

theorem left_inverse74 : matrix 36 inverse74 * minor74 = 1 := by
  exact check rows74 inverse74 column74 (by decide +kernel)

theorem det74 : minor74.det ≠ 0 := det_ne_zero left_inverse74

theorem rank74 : table74.rank = 36 := rank_eq table74 column74 det74

def column148 (i : Fin 73) : Fin 96 := columns148[i]

def table148 := matrix 96 rows148

def minor148 := table148.submatrix id column148

theorem left_inverse148 : matrix 73 inverse148 * minor148 = 1 := by
  exact check rows148 inverse148 column148 (by decide +kernel)

theorem det148 : minor148.det ≠ 0 := det_ne_zero left_inverse148

theorem rank148 : table148.rank = 73 := rank_eq table148 column148 det148

end Turns.Binary
