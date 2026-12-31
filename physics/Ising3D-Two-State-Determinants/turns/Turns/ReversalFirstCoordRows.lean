import Turns.ReversalFirstCoordScaled
import Turns.ReversalPolesInputs

/-! # The two normalizations of the scaled moment rows at the first pole -/

noncomputable section
namespace Turns.ReversalFirst

variable {F : Type*} [NormedField F] [CharZero F] {Q : ℚ} {A B C : Walk.Mat F} {s : F}

/-- The same multiplier Q occurs with the factor six inside or outside the row. -/
theorem ScaledMatch.rows (h : ScaledMatch A B C (Q : F) s) : Reversal.Poles.Rows Q s A B C := by
  intro n hn
  rw [Reversal.Poles.ruleOf, (div_eq_iff (by norm_num : (6 : F) ≠ 0)).mp (h n hn)]
  ring

theorem scaled_of_rows (h : Reversal.Poles.Rows Q s A B C) : ScaledMatch A B C (Q : F) s := by
  intro n hn
  change Walk.moment (Reversal.Poles.ruleOf A B C) n / 6 = _
  rw [h n hn, div_eq_iff (by norm_num : (6 : F) ≠ 0)]
  ring

end Turns.ReversalFirst
