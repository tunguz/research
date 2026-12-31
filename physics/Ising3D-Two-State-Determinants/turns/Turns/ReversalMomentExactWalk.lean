import Turns.ReversalMomentExactMatrix
import Turns.WalkSpin

/-!
# Agreement of the residual recurrence with the actual rooted walk

The site address stores three digits in base 64, centered at 17. Every
site requested through order 16 has each digit between 1 and 33.
-/

noncomputable section
namespace Turns.ReversalMoment.Exact
open Walk

variable {R : Type*} [CommRing R]

def length1 (x : Site) : ℕ := (x 0).natAbs + (x 1).natAbs + (x 2).natAbs

def siteCode (x : Site) : ℕ :=
  (x 0 + 17).toNat + 64*(x 1 + 17).toNat + 4096*(x 2 + 17).toNat

theorem length1_step (x : Site) (v : Ray) :
    length1 (x + Walk.step v) ≤ length1 x + 1 ∧ length1 x ≤ length1 (x + Walk.step v) + 1 := by
  rcases v with ⟨i, b⟩
  fin_cases i <;> cases b <;> simp [length1, Walk.step] <;> omega

theorem length1_zero {x : Site} : length1 x = 0 ↔ x = 0 := by
  constructor
  · intro h
    unfold length1 at h
    ext i
    fin_cases i <;> simp <;> omega
  · rintro rfl
    simp [length1]

theorem unsiteCode (x : Site) (hx : length1 x ≤ 16) :
    siteCode x % 64 = (x 0 + 17).toNat ∧ siteCode x / 64 % 64 = (x 1 + 17).toNat ∧
    siteCode x / 4096 = (x 2 + 17).toNat := by
  unfold length1 at hx
  simp only [siteCode]
  omega

theorem siteCode_dist (x : Site) (hx : length1 x ≤ 16) :
    dist (siteCode x % 64) + dist (siteCode x / 64 % 64) + dist (siteCode x / 4096) = length1 x := by
  obtain ⟨a, b, c⟩ := unsiteCode x hx
  rw [a, b, c]
  unfold length1 at *
  unfold dist
  omega

theorem siteCode_origin (x : Site) (hx : length1 x ≤ 16) : siteCode x = origin ↔ x = 0 := by
  constructor
  · intro h
    apply length1_zero.mp
    rw [← siteCode_dist x hx, h]
    decide
  · rintro rfl
    rfl

theorem advance_siteCode (x : Site) (hx : length1 x ≤ 16) (v : Ray) :
    advance (siteCode x) v = siteCode (x + Walk.step v) := by
  rcases v with ⟨i,b⟩
  unfold length1 at hx
  fin_cases i <;> cases b <;> simp [advance, siteCode, Walk.step] <;> omega

theorem walkBlock_next (T : Blocks R) (n : ℕ) (x : Site) (u v : Ray) :
    walkBlock T (n+1+1) u v (Walk.step u - x) =
      ∑ w : Ray, T u w * walkBlock T (n+1) w v (Walk.step w - (x + Walk.step w)) := by
  rw [walkBlock_succ]
  simp only [sub_eq_add_neg, neg_add, ← add_assoc, neg_add_cancel, zero_add]
  apply Finset.sum_congr rfl
  intro w _
  rw [add_right_comm, add_neg_cancel, zero_add]

theorem walkBlock_outside (T : Blocks R) (n : ℕ) (x : Site) (u v : Ray) (h : n < length1 x) :
    walkBlock T (n+1) u v (Walk.step u - x) = 0 := by
  induction n generalizing x u with
  | zero =>
    rw [walkBlock_one]
    have hx : x ≠ 0 := mt length1_zero.mpr (Nat.ne_of_gt h)
    simp [hx]
  | succ n ih =>
    rw [walkBlock_next]
    apply Finset.sum_eq_zero
    intro w _
    have h' := (length1_step x w).2
    rw [ih (x + Walk.step w) w (by omega), mul_zero]

theorem suffix_eq_walkBlock (T : Blocks R) (n : ℕ) (x : Site) (u : Ray)
    (h : length1 x + n ≤ 16) :
    suffixMatrix T n (siteCode x) u = walkBlock T (n+1) u (0,true) (Walk.step u - x) := by
  induction n generalizing x u with
  | zero =>
    rw [suffixMatrix, walkBlock_one]
    simp [siteCode_origin x (by omega)]
  | succ n ih =>
    rw [suffixMatrix, siteCode_dist x (by omega)]
    split
    · exact (walkBlock_outside _ _ _ _ _ (by assumption)).symm
    rw [walkBlock_next]
    apply Finset.sum_congr rfl
    intro w _
    have h' := (length1_step x w).1
    rw [advance_siteCode x (by omega), ih (x + Walk.step w) w (by omega)]

theorem suffix_first (T : Blocks R) (n : ℕ) (h : n + 1 ≤ 16) :
    suffixMatrix T n (origin+1) (0,true) = walkBlock T (n+1) (0,true) (0,true) 0 := by
  have e := suffix_eq_walkBlock T n (Walk.step (0,true)) (0,true)
    (by rw [show length1 (Walk.step (0,true)) = 1 by decide, add_comm]; exact h)
  rw [sub_self] at e
  exact e


theorem run_eq_root (x U V : R) (n : ℕ) (hn : 1 ≤ n) (hm : n ≤ 16) :
    run x U V n = (walkBlock (transfer x U V) n (0,true) (0,true) 0).trace := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  rw [run, Nat.succ_sub_one]
  have h (j : Bool) :
      suffix x U V j n (origin+1) 0 =
        col (walkBlock (transfer x U V) (n+1) (0,true) (0,true) 0) j := by
    rw [← suffix_first _ _ hm]
    exact matrix_suffix x U V j n (origin+1) 0
  rw [h, h, Matrix.trace_fin_two]
  rfl

end Turns.ReversalMoment.Exact
