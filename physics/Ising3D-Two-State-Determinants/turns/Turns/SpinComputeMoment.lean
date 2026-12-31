import Turns.SpinComputePauli
import Turns.WalkSpinRoot

/-! # Packed spinor recurrence and the constant-term walk

Up to length 20 the base-64 address has no carries between coordinates.
The distance cutoff removes only zero Laurent coefficients, by the
triangle inequality for the remaining steps.
-/

noncomputable section
namespace Turns.SpinCompute.Pauli

open Turns.Walk
open Turns.Reciprocal.Gauge (Block kernel kernel_one kernel_succ)

def distance (x : Site) : ℕ := (x 0).natAbs + (x 1).natAbs + (x 2).natAbs

def pack (x : Site) : ℕ :=
  loc (x 0 + 20).toNat (x 1 + 20).toNat (x 2 + 20).toNat

theorem distance_step (x : Site) (v : Ray) :
    distance (x + step v) ≤ distance x + 1 ∧ distance x ≤ distance (x + step v) + 1 := by
  rcases v with ⟨i, b⟩
  fin_cases i <;> cases b <;> simp [distance, step] <;> omega

theorem distance_zero {x : Site} : distance x = 0 ↔ x = 0 := by
  constructor
  · intro h
    unfold distance at h
    ext i
    fin_cases i <;> simp <;> omega
  · rintro rfl
    simp [distance]

theorem unpack (x : Site) (hx : distance x ≤ 20) :
    pack x % 64 = (x 0 + 20).toNat ∧ pack x / 64 % 64 = (x 1 + 20).toNat ∧
    pack x / 4096 = (x 2 + 20).toNat := by
  unfold distance at hx
  simp only [pack, loc, width, unit]
  omega

theorem pack_dist (x : Site) (hx : distance x ≤ 20) :
    dist (pack x % 64) + dist (pack x / 64 % 64) + dist (pack x / 4096) = distance x := by
  obtain ⟨a, b, c⟩ := unpack x hx
  rw [a, b, c]
  unfold distance at *
  unfold dist
  omega

theorem pack_origin (x : Site) (hx : distance x ≤ 20) : pack x = origin ↔ x = 0 := by
  constructor
  · intro h
    apply distance_zero.mp
    rw [← pack_dist x hx, h]
    decide
  · rintro rfl
    rfl

theorem advance_pack (x : Site) (hx : distance x < 20) (v : Ray) :
    advance (pack x) v = pack (x + step v) := by
  rcases v with ⟨i,b⟩
  unfold distance at hx
  fin_cases i <;> cases b <;> simp [advance, pack, loc, width, unit, step] <;> omega

theorem kernel_next (T : Blocks ℂ) (n : ℕ) (x : Site) (u v : Ray) :
    kernel T (n+1+1) u v (step u - x) =
      ∑ w : Ray, T u w * kernel T (n+1) w v (step w - (x + step w)) := by
  rw [kernel_succ]
  simp only [sub_eq_add_neg, neg_add, ← add_assoc, neg_add_cancel, zero_add]
  apply Finset.sum_congr rfl
  intro w _
  rw [add_right_comm, add_neg_cancel, zero_add]

theorem kernel_outside (T : Blocks ℂ) (n : ℕ) (x : Site) (u v : Ray) (h : n < distance x) :
    kernel T (n+1) u v (step u - x) = 0 := by
  induction n generalizing x u with
  | zero =>
    rw [kernel_one]
    have hx : x ≠ 0 := mt distance_zero.mpr (Nat.ne_of_gt h)
    simp [eq_sub_iff_add_eq, hx]
  | succ n ih =>
    rw [kernel_next]
    apply Finset.sum_eq_zero
    intro w _
    have h' := (distance_step x w).2
    rw [ih (x + step w) w (by omega), mul_zero]

theorem suffix_eq_kernel (T : Blocks ℂ) (n : ℕ) (x : Site) (u : Ray)
    (h : distance x + n ≤ 20) :
    suffixMatrix T n (pack x) u = kernel T (n+1) u (0,true) (step u - x) := by
  induction n generalizing x u with
  | zero =>
    rw [suffixMatrix, kernel_one]
    simp [pack_origin x (by omega), eq_sub_iff_add_eq]
  | succ n ih =>
    rw [suffixMatrix, pack_dist x (by omega)]
    split
    · exact (kernel_outside _ _ _ _ _ (by assumption)).symm
    rw [kernel_next]
    apply Finset.sum_congr rfl
    intro w _
    have h' := (distance_step x w).1
    rw [advance_pack x (by omega), ih (x + step w) w (by omega)]

theorem suffix_first (T : Blocks ℂ) (n : ℕ) (h : n + 1 ≤ 20) :
    suffixMatrix T n (origin+1) (0,true) = kernel T (n+1) (0,true) (0,true) 0 := by
  have e := suffix_eq_kernel T n (step (0,true)) (0,true)
    (by rw [show distance (step (0,true)) = 1 by decide, add_comm]; exact h)
  rw [sub_self] at e
  exact e

/-- The scalar recurrence agrees with half the Laurent constant-term trace
starting in the positive first direction, up to and including order 20. -/
theorem walk_eq_kernel (a b c f : ℂ) (n : ℕ) (h : n + 1 ≤ 20) :
    Turns.SpinCompute.walk (numeric a b c f) (n+1) =
      (kernel (Spin.reduced a b c f) (n+1) (0,true) (0,true) 0).trace / 2 := by
  rw [walk_eq_half_trace, Nat.add_sub_cancel, suffix_first _ _ h]


/-- The rooted scalar suffix is the normalized full Laurent moment. -/
theorem walk_eq_moment (a m n d : ℂ) (k : ℕ) (hk : 0 < k) (h : k ≤ 16) :
    Turns.SpinCompute.walk (numeric a m n d) k =
      moment (Spin.reduced a m n d) k / 12 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [walk_eq_kernel _ _ _ _ _ (by omega), Spin.reduced_rooted]
  rfl

end Turns.SpinCompute.Pauli
