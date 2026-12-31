import Turns.ReciprocalGauge
import Turns.ReciprocalWalk

/-! # Pauli matrices realize the four-component reciprocal recurrence -/

noncomputable section

namespace Turns.Reciprocal.Pauli
open Complex Gauge
open Turns.Walk (Ray rev)

theorem q_neg (i : Fin 3) : q (i, false) = -q (i, true) := by
  simp [q, Turns.Spin.U]

theorem q_xy : q (0, true) * q (1, true) = -q (2, true) := by
  simp [q, Turns.Spin.U, Turns.Spin.axis]

theorem q_yz : q (1, true) * q (2, true) = -q (0, true) := by
  simp [q, Turns.Spin.U, Turns.Spin.axis]

theorem q_zx : q (2, true) * q (0, true) = -q (1, true) := by
  simp [q, Turns.Spin.U, Turns.Spin.axis, I_mul_I]

theorem q_yx : q (1, true) * q (0, true) = q (2, true) := by
  simp [q, Turns.Spin.U, Turns.Spin.axis]

theorem q_zy : q (2, true) * q (1, true) = q (0, true) := by
  simp [q, Turns.Spin.U, Turns.Spin.axis]

theorem q_xz : q (0, true) * q (2, true) = q (1, true) := by
  simp [q, Turns.Spin.U, Turns.Spin.axis, I_mul_I]

/-- Coordinates with respect to `(1,iσ₁,iσ₂,iσ₃)`. -/
def matrix (p : Spinor ℂ) : Block :=
  p.w • (1 : Block) + p.x • q (0, true) + p.y • q (1, true) + p.z • q (2, true)

theorem matrix_plus (p r : Spinor ℂ) : matrix (plus p r) = matrix p + matrix r := by
  simp only [matrix, plus]
  module

theorem matrix_neg (p : Spinor ℂ) : matrix (neg p) = -matrix p := by
  simp only [matrix, neg]
  module

theorem matrix_act (t : ℂ) (p : Spinor ℂ) : matrix (act (t * ·) p) = t • matrix p := by
  simp only [matrix, act]
  module

theorem matrix_X (p : Spinor ℂ) : matrix (X p) = q (0, true) * matrix p := by
  simp only [matrix, X, mul_add, Matrix.mul_smul, mul_one, q_sq, q_xy, q_xz]
  module

theorem matrix_Y (p : Spinor ℂ) : matrix (Y p) = q (1, true) * matrix p := by
  simp only [matrix, Y, mul_add, Matrix.mul_smul, mul_one, q_sq, q_yz, q_yx]
  module

theorem matrix_Z (p : Spinor ℂ) : matrix (Z p) = q (2, true) * matrix p := by
  simp only [matrix, Z, mul_add, Matrix.mul_smul, mul_one, q_sq, q_zx, q_zy]
  module

theorem half_trace (p : Spinor ℂ) : (matrix p).trace / 2 = p.w := by
  simp [matrix, Matrix.trace_fin_two, q, Turns.Spin.U, Turns.Spin.axis]

theorem matrix_initial (a b c : ℂ) : matrix (initial (numeric a b c)) = 1 := by
  simp [matrix, initial, numeric]

theorem matrix_zero : matrix zero = 0 := by
  simp [matrix, zero]

def decode : Fin 6 → Ray :=
  ![(0,true), (0,false), (1,true), (1,false), (2,true), (2,false)]

theorem matrix_join (a b c : ℂ) (u : Fin 6) (p : Ray → Spinor ℂ) :
    matrix (join (numeric a b c) u
      (p (0,true)) (p (0,false)) (p (1,true)) (p (1,false)) (p (2,true)) (p (2,false))) =
      ∑ v : Ray, reciprocal q rev a b c 0 (decode u) v * matrix (p v) := by
  rw [Fintype.sum_prod_type]
  fin_cases u <;>
    simp [Fin.sum_univ_three, decode, join, turn, negX, negY, negZ,
      numeric, matrix_plus, matrix_act, matrix_neg, matrix_X, matrix_Y, matrix_Z, reciprocal,
      rev, q_neg, q_xy, q_yz, q_zx, q_yx, q_zy, q_xz, mul_add, sub_mul,
      add_mul] <;> module

def encode (v : Ray) : Fin 6 :=
  ![if v.2 then 0 else 1, if v.2 then 2 else 3, if v.2 then 4 else 5] v.1

theorem decode_encode (v : Ray) : decode (encode v) = v := by
  rcases v with ⟨i, b⟩
  fin_cases i <;> cases b <;> rfl

/-- Update the base-32 packed coordinates by one step. -/
def advance (d : ℕ) (v : Ray) : ℕ :=
  ![if v.2 then d+1 else d-1, if v.2 then d+32 else d-32,
    if v.2 then d+1024 else d-1024] v.1

/-- Matrix version of the recurrence. At depth zero only a return to the
origin contributes, with the closing turn to the first direction. -/
def suffixMatrix (T : Turns.Walk.Blocks ℂ) : ℕ → ℕ → Ray → Block
  | 0, d, u => if d == origin then T u (0,true) else 0
  | n+1, d, u =>
    if dist (d%32) + dist (d/32%32) + dist (d/1024) > n+1 then 0 else
      ∑ v : Ray, T u v * suffixMatrix T n (advance d v) v

theorem matrix_suffix (a b c : ℂ) (n d : ℕ) (u : Fin 6) :
    matrix (suffix (numeric a b c) n d u) =
      suffixMatrix (reciprocal q rev a b c 0) n d (decode u) := by
  induction n generalizing d u with
  | zero =>
    rw [suffix, suffixMatrix]
    split
    · let p : Ray → Spinor ℂ := fun v => if v = (0,true) then initial (numeric a b c) else zero
      refine (matrix_join a b c u p).trans ?_
      rw [Finset.sum_eq_single (0,true)]
      · simp [p, matrix_initial]
      · intro v _ h
        simp [p, h, matrix_zero]
      · simp
    · exact matrix_zero
  | succ n ih =>
    rw [suffix, suffixMatrix]
    split
    · exact matrix_zero
    · let p : Ray → Spinor ℂ := fun v => suffix (numeric a b c) n (advance d v) (encode v)
      refine (matrix_join a b c u p).trans ?_
      apply Finset.sum_congr rfl
      intro v _
      rw [show matrix (p v) = _ from ih (advance d v) (encode v), decode_encode]

/-- The numerical spinor recurrence gives the half-trace of the matrix recurrence. -/
theorem walk_eq_half_trace (a b c : ℂ) (n : ℕ) :
    Turns.Reciprocal.walk (numeric a b c) n =
      (suffixMatrix (reciprocal q rev a b c 0) (n-1) (origin+1) (0,true)).trace / 2 := by
  rw [Turns.Reciprocal.walk, ← half_trace]
  exact congrArg (fun M : Block => M.trace / 2) (matrix_suffix a b c (n-1) (origin+1) 0)

/-- Traces of path products determine the corresponding aggregate suffix trace,
including the distance cutoff and the closing turn. -/
theorem suffix_trace_congr (T U : Turns.Walk.Blocks ℂ) (n d : ℕ) (u : Ray) (A B : Block)
    (h : ∀ rays : List Ray, (A * Gauge.walk T u (0,true) rays).trace =
      (B * Gauge.walk U u (0,true) rays).trace) :
    (A * suffixMatrix T n d u).trace = (B * suffixMatrix U n d u).trace := by
  induction n generalizing d u A B with
  | zero =>
    rw [suffixMatrix, suffixMatrix]
    split
    · exact h []
    · simp
  | succ n ih =>
    rw [suffixMatrix, suffixMatrix]
    split
    · simp
    · rw [Finset.mul_sum, Finset.mul_sum, Matrix.trace_sum, Matrix.trace_sum]
      apply Finset.sum_congr rfl
      intro v _
      rw [← mul_assoc, ← mul_assoc]
      apply ih
      intro rays
      simpa only [Gauge.walk, mul_assoc] using h (v :: rays)

/-- A nonzero multiplier and a zero quadratic coefficient let one reuse
the three-parameter recurrence for the full five-parameter family.
A single choice of weights works in every degree. -/
theorem full_to_numeric (a b c d e l : ℂ) (hl : l ≠ 0)
    (h₂ : -l * Turns.Walk.moment (full a b c d e) 2 / 2 = 0) :
    d = 0 ∧ ∃ b' c' : ℂ, ∀ n : ℕ,
      Turns.Reciprocal.walk (numeric a b' c') n =
        (suffixMatrix (full a b c d e) (n-1) (origin+1) (0,true)).trace / 2 := by
  obtain ⟨hd, b', c', heq⟩ := eliminate_de a b c d e l hl h₂
  refine ⟨hd, b', c', fun n => ?_⟩
  rw [walk_eq_half_trace, ← full_zero]
  have h := suffix_trace_congr (full a b' c' 0 0) (full a b c d e) (n-1) (origin+1)
    (0,true) 1 1 (by simpa using heq (0,true))
  simpa only [one_mul] using congrArg (· / 2) h

end Turns.Reciprocal.Pauli
