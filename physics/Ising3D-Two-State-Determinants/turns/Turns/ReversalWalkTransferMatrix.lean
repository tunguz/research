import Turns.ReversalMixedWalkMatrix
import Turns.ReversalWalkTransfer

/-!
# The order-thirty transfer agrees with the Laurent walk

The triangle bound allows the displaced walk to use the full order-thirty
box. Its encoding uses six bits per coordinate, separately from the
polynomial coefficient encoding.
-/
noncomputable section
namespace Turns.Reversal.Packed
open Walk ReversalMixed.Walks

def newAdvance (d : ℕ) (v : Ray) : ℕ :=
  ![if v.2 then d+1 else d-1, if v.2 then d+64 else d-64,
    if v.2 then d+4096 else d-4096] v.1

variable {R : Type*} [CommRing R]
variable (U V W : Mat R)

set_option maxHeartbeats 1200000

def newSuffixMatrix (T : Blocks R) : ℕ → ℕ → Ray → Mat R
  | 0, d, u => if d == newOrigin then T u (0,true) else 0
  | n+1, d, u =>
    if newDist (d%64) + newDist (d/64%64) + newDist (d/4096) > n+1 then 0 else
      ∑ v : Ray, T u v * newSuffixMatrix T n (newAdvance d v) v

set_option maxRecDepth 12000 in
lemma matrix_newSuffix (n d : ℕ) (u : Ray) :
    matrix U V W (newSuffix (inputs U V W) n d (encode u)) =
      newSuffixMatrix (rule U W (fun _ _ => V)) n d u := by
  induction n generalizing d u with
  | zero =>
    rw [newSuffix, newSuffixMatrix]
    split
    · let p : Ray → Vec R := fun v => if v = (0,true) then one else zero
      refine (matrix_next U V W u p).trans ?_
      rw [Finset.sum_eq_single (0,true)]
      · simp [p,matrix_one]
      · intro v _ h
        simp [p,h,matrix_zero]
      · simp
    · exact matrix_zero U V W
  | succ n ih =>
    rw [newSuffix, newSuffixMatrix]
    split
    · exact matrix_zero U V W
    let p : Ray → Vec R := fun v => newSuffix (inputs U V W) n (newAdvance d v) (encode v)
    refine (matrix_next U V W u p).trans ?_
    apply Finset.sum_congr rfl
    intro v _
    rw [show matrix U V W (p v) = _ from ih (newAdvance d v) v]

def newPlace (x : Site) : ℕ :=
  (x 0 + 31).toNat + 64*(x 1 + 31).toNat + 4096*(x 2 + 31).toNat

theorem newPlace_dist (x : Site) (hx : distance x ≤ 30) :
    newDist (newPlace x % 64) + newDist (newPlace x / 64 % 64) + newDist (newPlace x / 4096) = distance x := by
  have hu : newPlace x % 64 = (x 0 + 31).toNat ∧ newPlace x / 64 % 64 = (x 1+31).toNat ∧
      newPlace x / 4096 = (x 2+31).toNat := by
    unfold distance at hx
    unfold newPlace
    omega
  rw [hu.1, hu.2.1, hu.2.2]
  unfold distance at *
  unfold newDist
  omega

theorem newPlace_newOrigin (x : Site) (hx : distance x ≤ 30) : newPlace x = newOrigin ↔ x = 0 := by
  constructor
  · intro h
    apply (distance_zero x).mp
    rw [← newPlace_dist x hx, h]
    decide
  · rintro rfl
    rfl

theorem newAdvance_newPlace (x : Site) (hx : distance x ≤ 30) (v : Ray) :
    newAdvance (newPlace x) v = newPlace (x + step v) := by
  rcases v with ⟨i,b⟩
  unfold distance at hx
  fin_cases i <;> cases b <;> simp [newAdvance,newPlace,step] <;> omega

theorem newSuffix_eq_block (T : Blocks R) (n : ℕ) (x : Site) (u : Ray)
    (h : distance x + n ≤ 30) :
    newSuffixMatrix T n (newPlace x) u = walkBlock T (n+1) u (0,true) (step u - x) := by
  induction n generalizing x u with
  | zero =>
    rw [newSuffixMatrix,block_one]
    simp [newPlace_newOrigin x (by omega)]
  | succ n ih =>
    rw [newSuffixMatrix,newPlace_dist x (by omega)]
    split
    · exact (block_outside _ _ _ _ _ (by assumption)).symm
    rw [block_next]
    apply Finset.sum_congr rfl
    intro w _
    have h' := (distance_step x w).1
    rw [newAdvance_newPlace x (by omega),ih (x+step w) w (by omega)]

theorem matrix_newRoot (n : ℕ) (hn : 0 < n) (hb : 2*n ≤ 30) :
    matrix U V W (newRoot (inputs U V W) n) =
      walkBlock (rule U W (fun _ _ => V)) (2*n) Reversal.start Reversal.start 0 := by
  have h := matrix_newSuffix U V W (2*n-1) (newOrigin+1) (0,true)
  have he := newSuffix_eq_block (rule U W (fun _ _ => V)) (2*n-1) (step (0,true)) (0,true)
    (by rw [show distance (step (0,true)) = 1 by decide]; omega)
  rw [sub_self,show 2*n-1+1=2*n by omega] at he
  exact h.trans he

end Turns.Reversal.Packed
