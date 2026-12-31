import Turns.ReciprocalPauli
import Turns.WalkSpinRoot

/-! # Packed spinor recurrence and the constant-term walk

Up to length 12 the base-32 address has no carries between coordinates.
The distance cutoff removes only zero Laurent coefficients, by the
triangle inequality for the remaining steps.
-/

noncomputable section
namespace Turns.Reciprocal.Pauli

open Turns.Walk
open Gauge (Block kernel kernel_one kernel_succ)

def distance (x : Site) : ℕ := (x 0).natAbs + (x 1).natAbs + (x 2).natAbs

def pack (x : Site) : ℕ :=
  loc (x 0 + 13).toNat (x 1 + 13).toNat (x 2 + 13).toNat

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

theorem unpack (x : Site) (hx : distance x ≤ 12) :
    pack x % 32 = (x 0 + 13).toNat ∧ pack x / 32 % 32 = (x 1 + 13).toNat ∧
    pack x / 1024 = (x 2 + 13).toNat := by
  unfold distance at hx
  simp only [pack, loc, width, unit]
  omega

theorem pack_dist (x : Site) (hx : distance x ≤ 12) :
    dist (pack x % 32) + dist (pack x / 32 % 32) + dist (pack x / 1024) = distance x := by
  obtain ⟨a, b, c⟩ := unpack x hx
  rw [a, b, c]
  unfold distance at *
  unfold dist
  omega

theorem pack_origin (x : Site) (hx : distance x ≤ 12) : pack x = origin ↔ x = 0 := by
  constructor
  · intro h
    apply distance_zero.mp
    rw [← pack_dist x hx, h]
    decide
  · rintro rfl
    rfl

theorem advance_pack (x : Site) (hx : distance x ≤ 12) (v : Ray) :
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
    (h : distance x + n ≤ 12) :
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

theorem suffix_first (T : Blocks ℂ) (n : ℕ) (h : n + 1 ≤ 12) :
    suffixMatrix T n (origin+1) (0,true) = kernel T (n+1) (0,true) (0,true) 0 := by
  have e := suffix_eq_kernel T n (step (0,true)) (0,true)
    (by rw [show distance (step (0,true)) = 1 by decide, add_comm]; exact h)
  rw [sub_self] at e
  exact e

/-- The scalar recurrence agrees with half the Laurent constant-term trace
starting in the positive first direction, up to and including order 12. -/
theorem walk_eq_kernel (a b c : ℂ) (n : ℕ) (h : n + 1 ≤ 12) :
    Turns.Reciprocal.walk (numeric a b c) (n+1) =
      (kernel (Gauge.reciprocal Gauge.q rev a b c 0) (n+1) (0,true) (0,true) 0).trace / 2 := by
  rw [walk_eq_half_trace, Nat.add_sub_cancel, suffix_first _ _ h]

/-- The Pauli convention in the general spinor family is `U u = -q u`. -/
theorem reciprocal_eq_block (a b c e : ℂ) :
    Gauge.reciprocal Gauge.q rev a b c e = Spin.block a b (-e) e (-c) := by
  rw [← Spin.rule_eq_block]
  funext u v
  simp only [rule, Gauge.reciprocal, @eq_comm Ray u v, @eq_comm Ray (rev u) v]
  split_ifs <;> try rfl
  simp only [Gauge.q, Spin.turn, neg_mul_neg]
  module

/-- The factor twelve combines six choices of initial direction and the
two-dimensional trace. The right-hand side is the actual Laurent moment. -/
theorem walk_eq_moment (a b c : ℂ) (n : ℕ) (hn : 0 < n) (h : n ≤ 12) :
    Turns.Reciprocal.walk (numeric a b c) n =
      moment (Gauge.full a b c 0 0) n / 12 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [walk_eq_kernel _ _ _ _ h, Gauge.full_zero, reciprocal_eq_block,
    Spin.moment_block_rooted _ _ _ _ _ (0,true)]
  unfold kernel walkBlock
  ring

/-- With a nonzero multiplier and zero quadratic pressure, the numerical
recurrence computes all required moments for a single reduced triple. -/
theorem full_moment_to_numeric (a b c d e l : ℂ) (hl : l ≠ 0)
    (h₂ : -l * moment (Gauge.full a b c d e) 2 / 2 = 0) :
    d = 0 ∧ ∃ b' c' : ℂ, ∀ n : ℕ, 0 < n → n ≤ 12 →
      Turns.Reciprocal.walk (numeric a b' c') n =
        moment (Gauge.full a b c d e) n / 12 := by
  obtain ⟨hd, b', c', heq⟩ := Gauge.eliminate_moment a b c d e l hl h₂
  refine ⟨hd, b', c', fun n hn h => ?_⟩
  rw [walk_eq_moment a b' c' n hn h]
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [heq]

end Turns.Reciprocal.Pauli
