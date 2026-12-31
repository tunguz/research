import Turns.ReversalMixedWalk
import Turns.ReversalWalkBasis
import Mathlib.Tactic.Module

/-! The eight scalar coordinates implement exact 2 × 2 matrix multiplication. -/
noncomputable section
namespace Turns.ReversalMixed.Walks
open Walk Reversal

variable {R : Type*} [CommRing R]
variable (U V W : Mat R)

def inputs : Inputs R :=
  ⟨U.trace,V.trace,W.trace,U.det,V.det,W.det,(U*V).trace,(U*W).trace,(V*W).trace⟩

def small (a b c d : R) : Mat R :=
  a • (1 : Mat R) + b • U + c • V + d • (V*U)

def matrix (v : Vec R) : Mat R :=
  small U V v.t v.x v.y v.z + W * small U V v.u v.v v.w v.q

lemma matrix_zero : matrix U V W zero = 0 := by simp [matrix,small,zero]

lemma matrix_one : matrix U V W one = 1 := by simp [matrix,small,one]

lemma matrix_add (v w : Vec R) :
    matrix U V W (plus v w) = matrix U V W v + matrix U V W w := by
  simp only [matrix,small,plus,Matrix.mul_smul,mul_add]
  module

lemma uvu : U * (V*U) = (-V.trace * U.det) • (1 : Mat R) +
    (U*V).trace • U + U.det • V := by
  conv_lhs => rw [← mul_assoc,polarization V U,Matrix.trace_mul_comm V U]
  simp only [add_mul, neg_mul, mul_assoc, Matrix.smul_mul, one_mul, cayley U, mul_sub,
    Matrix.mul_smul,mul_one]
  module

lemma left_commute (M : Mat R) : U * (W*M) =
    -(W*(U*M)) + W.trace • (U*M) + U.trace • (W*M) +
      ((U*W).trace - U.trace*W.trace) • M := by
  conv_lhs => rw [← mul_assoc,polarization W U,Matrix.trace_mul_comm W U]
  simp only [add_mul, neg_mul, mul_assoc, Matrix.smul_mul, one_mul]
  module

lemma left_small (a b c d : R) :
    U * small U V a b c d =
      small U V (((U*V).trace-U.trace*V.trace)*c - U.det*b - V.trace*U.det*d)
        (a+U.trace*b+V.trace*c+(U*V).trace*d) (U.trace*c+U.det*d) (-c) := by
  simp only [small, mul_add, Matrix.mul_smul, mul_one, uvu U V, cayley U]
  nth_rw 1 [polarization V U]
  rw [Matrix.trace_mul_comm V U]
  module

lemma right_small (a b c d : R) :
    V * small U V a b c d =
      small U V (-V.det*c) (-V.det*d) (a+V.trace*c) (b+V.trace*d) := by
  simp only [small, mul_add, Matrix.mul_smul, mul_one, ← mul_assoc, cayley V, sub_mul,
    Matrix.smul_mul, one_mul]
  module

set_option maxHeartbeats 1200000

lemma matrix_left (v : Vec R) : matrix U V W (straight (inputs U V W) v) =
    U * matrix U V W v := by
  rw [matrix,matrix,mul_add,left_commute U W]
  simp only [left_small]
  simp only [small,straight,inputs,mul_add,Matrix.mul_smul]
  module

lemma matrix_turn (v : Vec R) : matrix U V W (turn (inputs U V W) v) =
    V * matrix U V W v := by
  rw [matrix,matrix,mul_add,left_commute V W]
  simp only [right_small]
  simp only [small,turn,inputs,mul_add,Matrix.mul_smul]
  module

lemma matrix_back (v : Vec R) : matrix U V W (back (inputs U V W) v) =
    W * matrix U V W v := by
  rw [matrix,matrix,mul_add,← mul_assoc,cayley W]
  simp only [small,back,inputs,sub_mul,Matrix.smul_mul,one_mul,mul_add,Matrix.mul_smul]
  module

lemma matrix_trace (v : Vec R) (h : v.q = 0) :
    (matrix U V W v).trace = close (inputs U V W) v := by
  simp only [matrix,small,h,zero_smul,add_zero,mul_add,Matrix.mul_smul,mul_one,Matrix.trace_add,
    Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul, Matrix.trace_mul_comm V U,
    Matrix.trace_mul_comm W U, Matrix.trace_mul_comm W V, close, inputs]
  norm_num
  ring

end Turns.ReversalMixed.Walks
