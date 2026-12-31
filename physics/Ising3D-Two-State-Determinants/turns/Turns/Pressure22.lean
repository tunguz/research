import Turns.Pressure22Correct
import Turns.Pressure22TableFinal
import Turns.PressureTwentyFour

/-!
# The last pressure residue for cyclic elimination

The degree-22 row is recovered from a shell weighted over the integers.
The full target table through 24 now includes the divided row at 18
and follows from the actual cubic pressure coefficients.
-/

namespace Turns.Pressure

open Ternary

theorem ternary_log_scaled (L W Z : ℕ) (hw : 0 < W*Z) :
    boxLogScaled 11 (isoCount L W Z) % 3 =
      boxLogScaled 11 (read (result L W Z)) % 3 := by
  apply boxLogScaled_mod3
  intro j hj
  rw [read_result L W Z j hw hj, Nat.mod_mod]

theorem z_twenty_two : z 22 % 3 = 2 := by
  apply z_twenty_two_of_boxes
  · exact (ternary_log_scaled 5 4 4 (by decide)).trans packed544
  · exact (ternary_log_scaled 5 5 4 (by decide)).trans packed554
  · exact (ternary_log_scaled 6 4 4 (by decide)).trans packed644

theorem z_table_le_twenty_four_mod_three (n : ℕ) (hn : n ≤ 24) :
    z n % 3 = Residue.pressure n % 3 := by
  by_cases h : n = 22
  · subst n
    rw [z_twenty_two]
    decide
  · exact z_table_mod_three n hn h

theorem cyclic_target (q : ℤ) (n : ℕ) (hn : n ≤ 24) :
    Residue.target q n =
      if n = 18 then (((q * z 18 - (q * z 6)^3) / 3 : ℤ) : ZMod 3)
      else ((q * z n : ℤ) : ZMod 3) :=
  target_of_z22 z_twenty_two q n hn

end Turns.Pressure
