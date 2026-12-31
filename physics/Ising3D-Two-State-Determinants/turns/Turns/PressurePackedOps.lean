import Turns.PressurePackedAdd
import Turns.PressurePackedFlip

/-!
# Single-bond operations on packed entries

A vertical bond is forced by the current parity bit. An in-layer bond gives
two choices, and choosing it exchanges the parity at both ends.
-/

namespace Turns.Pressure.Packed

theorem xor_lt {i k n : ℕ} (hi : i < 2^n) (hk : k < n) :
    i ^^^ 2^k < 2^n :=
  Nat.xor_lt_two_pow hi (Nat.pow_lt_pow_right (by decide) hk)

private theorem lane_xor (w i x y : ℕ) :
    lane w i (x ^^^ y) = lane w i x ^^^ lane w i y := by
  apply Nat.eq_of_testBit_eq
  intro t
  by_cases ht : t < w <;> simp [lane, ht]

theorem lane_weigh (w n b k x i : ℕ) (hb : b ≤ w) (hk : k < n) (hi : i < 2^n) :
    lane w i (weigh w n b k x) = ((if i.testBit k then 2^b else 1) * lane w i x) % 2^w := by
  simp only [weigh, lane_addShift _ _ _ _ _ _ hb hi, lane_xor, lane_mask _ _ _ _ _ hk hi]
  cases h : i.testBit k <;> simp

theorem lane_bond (w n b j k x i : ℕ) (hb : b ≤ w) (hj : j < n) (hk : k < n) (hi : i < 2^n) :
    lane w i (bond w n b j k x) = (lane w i x + 2^b * lane w (i ^^^ 2^j ^^^ 2^k) x) % 2^w := by
  rw [bond, lane_addShift _ _ _ _ _ _ hb hi, lane_flip _ _ _ _ _ hk hi,
    lane_flip _ _ _ _ _ hj (xor_lt hi hk), Nat.xor_assoc, Nat.xor_comm (2^k), ← Nat.xor_assoc]

end Turns.Pressure.Packed
