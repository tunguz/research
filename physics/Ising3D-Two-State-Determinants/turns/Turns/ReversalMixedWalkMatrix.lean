import Turns.ReversalMixedWalkBasis
import Turns.ReversalMixedWalkData
import Turns.ReversalMixedWalkMap
import Turns.ReversalWalkRoot

/-!
# From the two exact mixed branches to the original Laurent moments

The packed displacement recurrence drops only suffixes which cannot return
to zero.  Its final trace has no contribution from the length-three basis
word, by the checked packing identity in each of the ten cases.
-/
noncomputable section
namespace Turns.ReversalMixed.Walks
open Walk

def encode (u : Ray) : ℕ :=
  ![if u.2 then 0 else 1, if u.2 then 2 else 3, if u.2 then 4 else 5] u.1

def advance (d : ℕ) (v : Ray) : ℕ :=
  ![if v.2 then d+1 else d-1, if v.2 then d+32 else d-32,
    if v.2 then d+1024 else d-1024] v.1

variable {R : Type*} [CommRing R]
variable (U V W : Mat R)

set_option maxHeartbeats 1200000

lemma matrix_next (u : Ray) (p : Ray → Vec R) :
    matrix U V W (next (inputs U V W) (encode u)
      (p (0,true)) (p (0,false)) (p (1,true)) (p (1,false)) (p (2,true)) (p (2,false))) =
      ∑ v : Ray, rule U W (fun _ _ => V) u v * matrix U V W (p v) := by
  rw [Fintype.sum_prod_type]
  rcases u with ⟨i,b⟩
  fin_cases i <;> cases b <;>
    simp [Fin.sum_univ_three,encode,next,join,matrix_add,matrix_left,matrix_turn,matrix_back,
      rev,rule,mul_add] <;> module

def suffixMatrix (T : Blocks R) : ℕ → ℕ → Ray → Mat R
  | 0, d, u => if d == origin then T u (0,true) else 0
  | n+1, d, u =>
    if dist (d%32) + dist (d/32%32) + dist (d/1024) > n+1 then 0 else
      ∑ v : Ray, T u v * suffixMatrix T n (advance d v) v

lemma matrix_suffix (n d : ℕ) (u : Ray) :
    matrix U V W (suffix (inputs U V W) n d (encode u)) =
      suffixMatrix (rule U W (fun _ _ => V)) n d u := by
  induction n generalizing d u with
  | zero =>
    rw [suffix, suffixMatrix]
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
    rw [suffix, suffixMatrix]
    split
    · exact matrix_zero U V W
    let p : Ray → Vec R := fun v => suffix (inputs U V W) n (advance d v) (encode v)
    refine (matrix_next U V W u p).trans ?_
    apply Finset.sum_congr rfl
    intro v _
    rw [show matrix U V W (p v) = _ from ih (advance d v) v]

def distance (x : Site) : ℕ := (x 0).natAbs + (x 1).natAbs + (x 2).natAbs

def place (x : Site) : ℕ :=
  (x 0 + 15).toNat + 32*(x 1 + 15).toNat + 1024*(x 2 + 15).toNat

theorem distance_step (x : Site) (v : Ray) :
    distance (x + step v) ≤ distance x + 1 ∧ distance x ≤ distance (x + step v) + 1 := by
  rcases v with ⟨i,b⟩
  fin_cases i <;> cases b <;> simp [distance,step] <;> omega

theorem distance_zero (x : Site) : distance x = 0 ↔ x = 0 := by
  constructor
  · intro h
    unfold distance at h
    ext i
    fin_cases i <;> simp <;> omega
  · rintro rfl
    simp [distance]

theorem place_dist (x : Site) (hx : distance x ≤ 14) :
    dist (place x % 32) + dist (place x / 32 % 32) + dist (place x / 1024) = distance x := by
  have hu : place x % 32 = (x 0 + 15).toNat ∧ place x / 32 % 32 = (x 1+15).toNat ∧
      place x / 1024 = (x 2+15).toNat := by
    unfold distance at hx
    unfold place
    omega
  rw [hu.1, hu.2.1, hu.2.2]
  unfold distance at *
  unfold dist
  omega

theorem place_origin (x : Site) (hx : distance x ≤ 14) : place x = origin ↔ x = 0 := by
  constructor
  · intro h
    apply (distance_zero x).mp
    rw [← place_dist x hx, h]
    decide
  · rintro rfl
    rfl

theorem advance_place (x : Site) (hx : distance x ≤ 14) (v : Ray) :
    advance (place x) v = place (x + step v) := by
  rcases v with ⟨i,b⟩
  unfold distance at hx
  fin_cases i <;> cases b <;> simp [advance,place,step] <;> omega

theorem block_one (T : Blocks R) (x : Site) (u v : Ray) :
    walkBlock T 1 u v (step u - x) = if x = 0 then T u v else 0 := by
  rw [walkBlock_succ]
  simp [walkBlock_zero,sub_eq_add_neg, ← add_assoc]
  by_cases hx : x = 0 <;> simp [hx]

theorem block_next (T : Blocks R) (n : ℕ) (x : Site) (u v : Ray) :
    walkBlock T (n+1+1) u v (step u - x) =
      ∑ w : Ray, T u w * walkBlock T (n+1) w v (step w - (x + step w)) := by
  rw [walkBlock_succ]
  simp only [sub_eq_add_neg, neg_add, ← add_assoc, neg_add_cancel, zero_add]
  apply Finset.sum_congr rfl
  intro w _
  rw [add_right_comm, add_neg_cancel, zero_add]

theorem block_outside (T : Blocks R) (n : ℕ) (x : Site) (u v : Ray) (h : n < distance x) :
    walkBlock T (n+1) u v (step u - x) = 0 := by
  induction n generalizing x u with
  | zero =>
    rw [block_one,ite_eq_right (mt (distance_zero x).mpr (Nat.ne_of_gt h))]
  | succ n ih =>
    rw [block_next]
    apply Finset.sum_eq_zero
    intro w _
    have h' := (distance_step x w).2
    rw [ih (x+step w) w (by omega),mul_zero]

theorem suffix_eq_block (T : Blocks R) (n : ℕ) (x : Site) (u : Ray)
    (h : distance x + n ≤ 14) :
    suffixMatrix T n (place x) u = walkBlock T (n+1) u (0,true) (step u - x) := by
  induction n generalizing x u with
  | zero =>
    rw [suffixMatrix,block_one]
    simp [place_origin x (by omega)]
  | succ n ih =>
    rw [suffixMatrix,place_dist x (by omega)]
    split
    · exact (block_outside _ _ _ _ _ (by assumption)).symm
    rw [block_next]
    apply Finset.sum_congr rfl
    intro w _
    have h' := (distance_step x w).1
    rw [advance_place x (by omega),ih (x+step w) w (by omega)]

theorem matrix_root (n : ℕ) (hn : used n) :
    matrix U V W (root (inputs U V W) n) =
      walkBlock (rule U W (fun _ _ => V)) (2*n) Reversal.start Reversal.start 0 := by
  have h := matrix_suffix U V W (2*n-1) (origin+1) (0,true)
  have he := suffix_eq_block (rule U W (fun _ _ => V)) (2*n-1) (step (0,true)) (0,true)
    (by rw [show distance (step (0,true)) = 1 by decide]; unfold used at hn; omega)
  rw [sub_self,show 2*n-1+1=2*n by unfold used at hn; omega] at he
  exact h.trans he

/-- Each of the five checked rows is the true normalized Laurent moment. -/
theorem moment_row {U V W : Mat R} {j : Bool} {K r l : R}
    (h : inputs U V W = params j K r l) {n : ℕ} (hn : used n) :
    moment (rule U W (fun _ _ => V)) (2*n) = 6 * row j n K r l := by
  obtain ⟨_,hc⟩ := cert_used j n hn
  have hq := (checked hc hn K r l).1
  rw [← h] at hq
  rw [Reversal.rooted,← matrix_root _ _ _ _ hn,matrix_trace _ _ _ _ hq,h]
  rfl

end Turns.ReversalMixed.Walks
