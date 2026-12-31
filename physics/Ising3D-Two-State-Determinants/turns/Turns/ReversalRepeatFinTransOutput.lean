import Turns.ReversalRepeatFinTransCalc

/-! # The output table as a negative summand -/
noncomputable section
namespace Turns.Reversal.Poles.Secondary.Trans
open MvPolynomial

theorem val_output (g d e b m h z t c : ℕ) (hl : legal g d e b m h z t c = true) :
    val (output g d e b m h z t c) = -Finite.mono g d e b m h z t c := by
  simp only [legal,beq_iff_eq,Nat.add_eq_zero_iff] at hl
  simp [val,output,term,base,Finite.mono,hl,Finite.two]
  ring

theorem ev_output {xs : List ℕ} (h : xs.all (Finite.decode legal) = true) :
    ev (xs.map (Finite.decode output)) = -Finite.polynomial xs := by
  induction xs with
  | nil => simp [ev,Finite.polynomial]
  | cons x xs ih =>
    simp only [List.all_cons,Bool.and_eq_true] at h
    have he : val (Finite.decode output x) = -Finite.decode Finite.mono x :=
      val_output _ _ _ _ _ _ _ _ _ h.1
    change val _ + ev (xs.map (Finite.decode output)) =
      -(Finite.decode Finite.mono x + Finite.polynomial xs)
    rw [he,ih h.2,neg_add]

end Turns.Reversal.Poles.Secondary.Trans
