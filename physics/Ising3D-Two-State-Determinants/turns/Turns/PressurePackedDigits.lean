import Turns.PressureSmallBase
import Turns.PressureTransferLog

/-!
# Truncation of the box logarithm

The logarithm recurrence through degree `n` only reads the first `n + 1`
counts. Each of those counts occupies two digit positions in a truncated
isotropic transfer.
-/

namespace Turns.Pressure
open Ising3D

private theorem packed_digit (x b j n : ℕ) (hj : j ≤ n) :
    x / 2 ^ (b * (2 * j)) % 2 ^ (2 * b) =
      x % 2 ^ (b * (2 * n + 2)) / 2 ^ (b * (2 * j)) % 2 ^ (2 * b) := by
  have hd : 2 ^ (b * (2 * j)) * 2 ^ (2 * b) ∣ (2 : ℕ) ^ (b * (2 * n + 2)) := by
    rw [← pow_add, mul_comm 2 b, ← mul_add]
    exact pow_dvd_pow _ (Nat.mul_le_mul_left b (by omega))
  rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ hd]

/-- The low `b * (2*n + 2)` bits suffice to recover the scaled logarithmic
coefficient of the free box at index `n`. -/
theorem boxLogScaled_small (L W Z n b : ℕ)
    (hb : ∀ k ≤ 2 * n, (boxNb L W Z).choose k < 2 ^ (2 * b)) :
    boxLogScaled n (isoCount L W Z) =
      boxLogScaled n (fun j ↦ ((stripModel W Z (2 ^ b) (2 ^ b) (2 ^ b) L %
        2 ^ (b * (2 * n + 2))) / 2 ^ (b * (2 * j))) % 2 ^ (2 * b)) := by
  apply boxLogScaled_congr
  intro j hj
  rw [isoCount_small_even L W Z b j (fun k hk ↦ hb k (by omega))]
  exact packed_digit _ _ _ _ hj

end Turns.Pressure
