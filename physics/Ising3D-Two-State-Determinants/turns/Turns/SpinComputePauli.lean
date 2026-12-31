import Turns.ReciprocalPauli
import Turns.WalkSpinRoot
import Turns.SpinComputeWalk

/-! # Pauli matrices realize the four-component general spinor recurrence -/

noncomputable section

namespace Turns.SpinCompute.Pauli
open Complex Turns.Reciprocal.Gauge
open Turns.Reciprocal.Pauli (q_neg q_xy q_yz q_zx q_yx q_zy q_xz decode encode decode_encode)
open Turns.Walk (Ray)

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

theorem matrix_initial (a b c f : ℂ) : matrix (initial (numeric a b c f)) = 1 := by
  simp [matrix, initial, numeric]

theorem matrix_zero : matrix zero = 0 := by
  simp [matrix, zero]

private theorem U_eq (u : Ray) : Spin.U u = -q u := by simp [q]

set_option maxHeartbeats 5000000 in
theorem matrix_join (a b c f : ℂ) (u : Fin 6) (p : Ray → Spinor ℂ) :
    matrix (join (numeric a b c f) u
      (p (0,true)) (p (0,false)) (p (1,true)) (p (1,false)) (p (2,true)) (p (2,false))) =
      ∑ v : Ray, Spin.reduced a b c f (decode u) v * matrix (p v) := by
  rw [Fintype.sum_prod_type]
  fin_cases u <;>
    simp [Fin.sum_univ_three, decode, join, turn, negX, negY, negZ,
      numeric, matrix_plus, matrix_act, matrix_neg, matrix_X, matrix_Y, matrix_Z, Spin.reduced, Spin.block, Spin.turn, U_eq,
      q_neg, q_xy, q_yz, q_zx, q_yx, q_zy, q_xz, mul_add,
      add_mul] <;> module

/-- Update the base-64 packed coordinates by one step. -/
def advance (d : ℕ) (v : Ray) : ℕ :=
  ![if v.2 then d+1 else d-1, if v.2 then d+64 else d-64,
    if v.2 then d+4096 else d-4096] v.1

/-- Matrix version of the recurrence. At depth zero only a return to the
origin contributes, with the closing turn to the first direction. -/
def suffixMatrix (T : Turns.Walk.Blocks ℂ) : ℕ → ℕ → Ray → Block
  | 0, d, u => if d == origin then T u (0,true) else 0
  | n+1, d, u =>
    if dist (d%64) + dist (d/64%64) + dist (d/4096) > n+1 then 0 else
      ∑ v : Ray, T u v * suffixMatrix T n (advance d v) v

set_option maxRecDepth 8192 in
theorem matrix_suffix (a b c f : ℂ) (n d : ℕ) (u : Fin 6) :
    matrix (suffix (numeric a b c f) n d u) =
      suffixMatrix (Spin.reduced a b c f) n d (decode u) := by
  induction n generalizing d u with
  | zero =>
    rw [suffix, suffixMatrix]
    split
    · let p : Ray → Spinor ℂ := fun v => if v = (0,true) then initial (numeric a b c f) else zero
      refine (matrix_join a b c f u p).trans ?_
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
    · let p : Ray → Spinor ℂ := fun v => suffix (numeric a b c f) n (advance d v) (encode v)
      refine (matrix_join a b c f u p).trans ?_
      apply Finset.sum_congr rfl
      intro v _
      rw [show matrix (p v) = _ from ih (advance d v) (encode v), decode_encode]

/-- The numerical spinor recurrence gives the half-trace of the matrix recurrence. -/
theorem walk_eq_half_trace (a b c f : ℂ) (n : ℕ) :
    Turns.SpinCompute.walk (numeric a b c f) n =
      (suffixMatrix (Spin.reduced a b c f) (n-1) (origin+1) (0,true)).trace / 2 := by
  rw [Turns.SpinCompute.walk, ← half_trace]
  exact congrArg (fun M : Block => M.trace / 2) (matrix_suffix a b c f (n-1) (origin+1) 0)

end Turns.SpinCompute.Pauli
