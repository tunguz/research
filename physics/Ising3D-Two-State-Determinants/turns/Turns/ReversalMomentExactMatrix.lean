import Turns.ReversalMomentExactRun
import Turns.WalkBlock
import Turns.ReciprocalPauli

/-!
# From column recurrence to the trace of a matrix walk

Use the residual representative multiplied by two. The six ray codes coincide
with those of the Pauli calculation. No Pauli identities enter the walk.
-/

noncomputable section
namespace Turns.ReversalMoment.Exact
open Walk
open Reciprocal.Pauli (encode decode decode_encode)

variable {R : Type*} [CommRing R]

def A2 (x U : R) : Mat R := !![0, -2*(x+U); 2, 2*(1+x)]
def B2 (V : R) : Mat R := !![0, 2*V; 0, 0]
def C2 (x : R) : Mat R := !![2, 1+x^2; -2, -2*x]

def transfer (x U V : R) := rule (A2 x U) (C2 x) (fun _ _ => B2 V)

def col (M : Mat R) (j : Bool) : Col R :=
  ⟨M 0 (if j then 1 else 0), M 1 (if j then 1 else 0)⟩

theorem col_zero (j : Bool) : col (0 : Mat R) j = zero := rfl

set_option maxHeartbeats 4000000 in
theorem col_join (x U V : R) (j : Bool) (u : Fin 6) (p : Ray → Mat R) :
    join x U V u
      (col (p (0,true)) j) (col (p (0,false)) j)
      (col (p (1,true)) j) (col (p (1,false)) j)
      (col (p (2,true)) j) (col (p (2,false)) j) =
    col (∑ v : Ray, transfer x U V (decode u) v * p v) j := by
  rw [Fintype.sum_prod_type]
  fin_cases u <;>
    simp [Fin.sum_univ_three, decode, join, step, col, transfer, rule, rev, A2, C2, B2,
      Matrix.vecMul, dotProduct, Fin.sum_univ_two] <;> constructor <;> ring

def advance (d : ℕ) (v : Ray) : ℕ :=
  ![if v.2 then d+1 else d-1, if v.2 then d+64 else d-64,
    if v.2 then d+4096 else d-4096] v.1

def suffixMatrix (T : Blocks R) : ℕ → ℕ → Ray → Mat R
  | 0, d, u => if d == origin then T u (0,true) else 0
  | n+1, d, u =>
    if dist (d%64) + dist (d/64%64) + dist (d/4096) > n+1 then 0 else
      ∑ v : Ray, T u v * suffixMatrix T n (advance d v) v

set_option maxRecDepth 25000 in
theorem matrix_suffix (x U V : R) (j : Bool) (n d : ℕ) (u : Fin 6) :
    suffix x U V j n d u = col (suffixMatrix (transfer x U V) n d (decode u)) j := by
  induction n generalizing d u with
  | zero =>
    rw [suffix, suffixMatrix]
    split
    · let p : Ray → Mat R := fun v => if v = (0,true) then 1 else 0
      have h := col_join x U V j u p
      have hi : col (1 : Mat R) j = (if j then ⟨0, 1⟩ else ⟨1,0⟩) := by cases j <;> rfl
      simpa [p, hi, col_zero] using h
    · rfl
  | succ n ih =>
    rw [suffix, suffixMatrix]
    split
    · rfl
    · let p : Ray → Mat R := fun v => suffixMatrix (transfer x U V) n (advance d v) v
      have hi (v : Ray) : suffix x U V j n (advance d v) (encode v) = col (p v) j := by
        rw [ih, decode_encode]
      have he := col_join x U V j u p
      rw [← hi, ← hi, ← hi, ← hi, ← hi, ← hi] at he
      exact he

end Turns.ReversalMoment.Exact
