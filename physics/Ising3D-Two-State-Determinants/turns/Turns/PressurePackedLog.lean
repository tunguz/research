import Turns.PressurePackedCorrect
import Turns.PressurePackedDigits

/-!
# Extracting a logarithm coefficient from the packed transfer

Every even subgraph occupies two base-`2^b` positions in the output.
A binomial bound on the number of subgraphs of each possible size suffices.
-/

namespace Turns.Pressure

open Ising3D

theorem boxLogScaled_packed (L W Z n b : ℕ)
    (hb : ∀ k ≤ 2*n, (boxNb L W Z).choose k < 2^(2*b)) :
    boxLogScaled n (isoCount L W Z) = boxLogScaled n (fun j ↦
      (Packed.evaluate (b*(2*n+2)) b L W Z / 2^(b*(2*j))) % 2^(2*b)) := by
  rw [Packed.evaluate_eq _ _ _ _ _ (Nat.le_mul_of_pos_right _ (by omega))]
  exact boxLogScaled_small L W Z n b hb

/-- Bounded form for direct kernel checks. Replacing binomial recursion
with descending factorials keeps the bit-width check inexpensive. -/
theorem packed_log (L W Z n b : ℕ)
    (hb : ∀ k : Fin (2*n+1),
      (boxNb L W Z).descFactorial k.val / k.val.factorial < 2^(2*b)) :
    boxLogScaled n (isoCount L W Z) = boxLogScaled n (fun j ↦
      (Packed.evaluate (b*(2*n+2)) b L W Z / 2^(b*(2*j))) % 2^(2*b)) := by
  apply boxLogScaled_packed
  intro k hk
  rw [Nat.choose_eq_descFactorial_div_factorial]
  exact hb ⟨k, Nat.lt_succ_of_le hk⟩

end Turns.Pressure
