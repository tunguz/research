import Turns.ReversalFinitePack

/-!
# Masks for the reversal certificates

Group 32-bit lanes into blocks of 33 and then 1089. Each of the 17
planes has a triangular support and the rows with the same remaining
weight use the same block.
-/
namespace Turns.Reversal.Pack

set_option exponentiation.threshold 18513

def inner (i : ℕ) := i % 33 + (i / 33) % 33 + 2*(i / 1089)

private abbrev B : ℕ := 4294967296

private def rows (m : ℕ) (f : ℕ → ℕ) : ℕ → ℕ
  := Nat.rec 0 (fun k v => v + (f k <<< (32*(k*m))))

private def line (w t : ℕ) : ℕ :=
  (((1 <<< (32 * min 33 (w+1))) - 1) / 4294967295) * ((1 <<< t) - 1)

private def plane (w t : ℕ) : ℕ :=
  rows 33 (fun a => if a ≤ w then line (w - a) t else 0) 33

def mask (w t : ℕ) : ℕ :=
  rows 1089 (fun d => if 2*d ≤ w then plane (w - 2*d) t else 0) 17

/-- Force the residual weight before expanding a whole mask, so that
different input expressions with the same weight can reuse it. -/
private def cached (w t : ℕ) : ℕ :=
  Nat.casesOn w (mask 0 t) (fun k => mask (k+1) t)

private theorem cached_eq (w t : ℕ) : cached w t = mask w t := by
  cases w <;> rfl

def check (w t n : ℕ) : Bool := (n &&& cached w t) == n

private theorem check_eq {w t n : ℕ} (hc : check w t n = true) : n &&& mask w t = n := by
  rw [check, cached_eq] at hc
  exact eq_of_beq hc

private theorem rows_step (m : ℕ) (f : ℕ → ℕ) (k : ℕ) :
    rows m f (k+1) = rows m f k + B^(k*m) * f k := by
  change rows m f k + (f k <<< (32*(k*m))) = _
  rw [Nat.shiftLeft_eq, pow_mul, Nat.mul_comm (f k)]
  rfl

private theorem rows_lt {m : ℕ} {f : ℕ → ℕ} (hf : ∀ j, f j < B^m) (k : ℕ) :
    rows m f k < B^(k*m) := by
  induction k with
  | zero => simp [rows]
  | succ k ih =>
    rw [rows_step, Nat.succ_mul, pow_add]
    calc
      _ < B^(k*m) + B^(k*m) * f k := Nat.add_lt_add_right ih _
      _ = B^(k*m) * (f k + 1) := by rw [Nat.mul_succ, Nat.add_comm]
      _ ≤ _ := Nat.mul_le_mul_left _ (hf k)

private def atLane (x i : ℕ) : ℕ := x / B^i % B

private theorem lane_low (x y i k : ℕ) (hi : i < k) :
    atLane (x + B^k*y) i = atLane x i := by
  unfold atLane
  rw [← Nat.mod_mul_right_div_self, ← pow_succ, ← Nat.mod_mul_right_div_self x, ← pow_succ]
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (show i+1 ≤ k from hi)
  rw [hj, pow_add, Nat.mul_assoc, Nat.add_mul_mod_self_left]

private theorem lane_high (x y i k : ℕ) (hx : x < B^k) (hi : k ≤ i) :
    atLane (x + B^k*y) i = atLane y (i - k) := by
  have hp : 0 < B^k := Nat.pow_pos (by decide)
  unfold atLane
  rw [show B^i = B^k * B^(i-k) by rw [← pow_add, Nat.add_sub_of_le hi],
    ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hx, Nat.zero_add]

private theorem lane_rows {m : ℕ} {f : ℕ → ℕ} (_hm : 0 < m) (hf : ∀ j, f j < B^m)
    (k i : ℕ) (hi : i < k*m) :
    atLane (rows m f k) i = atLane (f (i/m)) (i%m) := by
  induction k with
  | zero => simp at hi
  | succ k ih =>
    rw [rows_step]
    by_cases hlo : i < k*m
    · rw [lane_low _ _ _ _ hlo, ih hlo]
    · have he := Nat.div_eq_of_lt_le (Nat.le_of_not_gt hlo) hi
      rw [lane_high _ _ _ _ (rows_lt hf k) (Nat.le_of_not_gt hlo), Nat.mod_eq_sub_mul_div, he,
        Nat.mul_comm m k]

private theorem elem_lt {t : ℕ} (ht : t < 32) (w b : ℕ) :
    (if b ≤ w then (1 <<< t)-1 else 0) < B^1 := by
  rw [pow_one, Nat.one_shiftLeft]
  have hh : 2^t < B := Nat.pow_lt_pow_right (by decide) ht
  split
  · exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) hh
  · decide

private theorem geometric_step (k : ℕ) :
    (B^(k+1) - 1) / 4294967295 = (B^k - 1) / 4294967295 + B^k := by
  have he : B^(k+1) - 1 = B^k - 1 + 4294967295 * B^k := by
    rw [pow_succ, Nat.mul_comm]
    have hp : 0 < B^k := Nat.pow_pos (by decide)
    unfold B at *
    omega
  rw [he, Nat.add_mul_div_left _ _ (by decide)]

private theorem line_rows (w t k : ℕ) :
    ((B^(min k (w+1)) - 1) / 4294967295) * ((1 <<< t)-1) =
    rows 1 (fun b => if b ≤ w then (1 <<< t)-1 else 0) k := by
  induction k with
  | zero => simp [rows]
  | succ k ih =>
    rw [rows_step, ← ih, Nat.mul_one]
    split
    · next h =>
        rw [min_eq_left (Nat.succ_le_succ h), min_eq_left (Nat.le_succ_of_le h),
          geometric_step, Nat.add_mul]
    · next h =>
        rw [min_eq_right (by omega : w+1 ≤ k+1), min_eq_right (by omega : w+1 ≤ k),
          Nat.mul_zero]
        simp only [Nat.add_zero]

private theorem line_eq (w t : ℕ) :
    line w t = rows 1 (fun b => if b ≤ w then (1 <<< t)-1 else 0) 33 := by
  rw [line, Nat.one_shiftLeft (32 * _), pow_mul]
  exact line_rows w t 33

private theorem line_lt {t : ℕ} (ht : t < 32) (w : ℕ) : line w t < B^33 := by
  rw [line_eq]
  exact rows_lt (elem_lt ht w) 33

private theorem plane_row_lt {t : ℕ} (ht : t < 32) (w a : ℕ) :
    (if a ≤ w then line (w - a) t else 0) < B^33 := by
  split
  · apply line_lt ht
  · exact Nat.pow_pos (by decide)

private theorem plane_lt {t : ℕ} (ht : t < 32) (w : ℕ) : plane w t < B^1089 :=
  rows_lt (plane_row_lt ht w) 33

private theorem mask_row_lt {t : ℕ} (ht : t < 32) (w d : ℕ) :
    (if 2*d ≤ w then plane (w - 2*d) t else 0) < B^1089 := by
  split
  · apply plane_lt ht
  · exact Nat.pow_pos (by decide)

private theorem mask_lt {t : ℕ} (ht : t < 32) (w : ℕ) : mask w t < B^18513 :=
  rows_lt (mask_row_lt ht w) 17

private theorem lane_zero (i : ℕ) : atLane 0 i = 0 := by simp [atLane]

private theorem lane_line {t : ℕ} (ht : t < 32) (w i : ℕ) (hi : i < 33) :
    atLane (line w t) i = if i ≤ w then 2^t-1 else 0 := by
  rw [line_eq, lane_rows (by decide : 0 < 1) (elem_lt ht w) _ _ hi, Nat.div_one, Nat.mod_one]
  have h := elem_lt ht w i
  rw [pow_one] at h
  rw [atLane, pow_zero, Nat.div_one, Nat.mod_eq_of_lt h, Nat.one_shiftLeft]

private theorem lane_plane {t : ℕ} (ht : t < 32) (w i : ℕ) (hi : i < 1089) :
    atLane (plane w t) i = if i%33 + i/33 ≤ w then 2^t-1 else 0 := by
  rw [plane, lane_rows (by decide : 0 < 33) (plane_row_lt ht w) _ _ hi]
  split
  · rw [lane_line ht _ _ (Nat.mod_lt i (by decide))]
    split_ifs <;> first | rfl | omega
  · rw [lane_zero, ite_eq_right (by omega)]

theorem mask_digit {t : ℕ} (ht : t < 32) (w i : ℕ) (hi : i < 18513) :
    (mask w t >>> (32*i)) % 4294967296 = if inner i ≤ w then 2^t-1 else 0 := by
  rw [Nat.shiftRight_eq_div_pow, pow_mul]
  change atLane (mask w t) i = _
  rw [mask, lane_rows (by decide : 0 < 1089) (mask_row_lt ht w) _ _ hi, inner]
  split
  · rw [lane_plane ht _ _ (Nat.mod_lt i (by decide))]
    split_ifs <;> first | rfl | omega
  · rw [lane_zero, ite_eq_right (by omega)]

theorem check_size {w t n : ℕ} (ht : t < 32) (hc : check w t n = true) :
    n < 1 <<< (32*18513) := by
  have he := check_eq hc
  have hu : n ≤ mask w t := he ▸ Nat.and_le_right (n := n)
  have hd (k : ℕ) : 1 <<< (32*k) = B^k := by rw [Nat.one_shiftLeft, pow_mul]; rfl
  rw [hd]
  exact lt_of_le_of_lt hu (mask_lt ht w)

theorem check_bound {w t n : ℕ} (ht : t < 32) (hc : check w t n = true) (i : ℕ) :
    (unpack n).coeff i < 2^t := by
  apply unpack_bound ht (check_eq hc) _ i
  intro j hj
  rw [mask_digit ht w j hj]
  have := Nat.two_pow_pos t
  split <;> omega

theorem check_support {w t n : ℕ} (ht : t < 32) (hc : check w t n = true) {i : ℕ}
    (hi : (unpack n).coeff i ≠ 0) : i < 18513 ∧ inner i ≤ w := by
  rw [unpack_coeff] at hi
  split at hi
  · next h =>
      refine ⟨h, ?_⟩
      by_contra hw
      have he : n &&& mask w t = n := check_eq hc
      apply hi
      rw [← he, Nat.shiftRight_and_distrib, show 4294967296 = (2:ℕ)^32 from rfl,
        Nat.and_mod_two_pow]
      have hz := mask_digit ht w i h
      rw [ite_eq_right hw] at hz
      rw [show (mask w t >>> (32*i)) % 2^32 = 0 from hz, Nat.and_zero]
  · exact absurd rfl hi

end Turns.Reversal.Pack
