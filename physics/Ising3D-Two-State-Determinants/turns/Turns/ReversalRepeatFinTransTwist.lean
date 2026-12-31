import Turns.ReversalRepeatFinTransOutput

/-!
# Specialization of the sixth active variable

The two longest rows are first evaluated with I=Z. Substituting I=sZ
afterwards gives all three charts without repeating the large projection.
-/

noncomputable section
namespace Turns.Reversal.Poles.Secondary.Trans
open MvPolynomial

def twist (s : ℕ) : Poly →+* Poly := eval₂Hom C (fun j => if j = 6 then (s : Poly) * X 6 else X j)

theorem twist_term (s g d e b m i c : ℕ) :
    twist s (val (term g d e b m i c)) = val (term g d e b m i (c*s^i)) := by
  simp [val,term,twist,base,mul_pow]
  ring

theorem twist_move (s g d e b i c : ℕ) (l : List (ℕ × ℕ × ℕ)) :
    twist s (ev (l.map (move g d e b i (c*1^i)))) =
      ev (l.map (move g d e b i (c*s^i))) := by
  simp only [ev,map_list_sum,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro x _
  simp only [Function.comp_apply,move,twist_term,one_pow,mul_one]
  rw [mul_right_comm]

theorem twist_part (w s a b r d e g h i c : ℕ) :
    twist s (ev (part w 1 a b r d e g h i c)) =
      ev (part w s a b r d e g h i c) := by
  unfold part
  dsimp only
  split
  · exact twist_move _ _ _ _ _ _ _ _
  · simp [ev]

theorem twist_image (w s : ℕ) (xs : List ℕ) :
    twist s (all (image w 1 xs)) = all (image w s xs) := by
  simp only [all,image,map_list_sum,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro x _
  exact twist_part _ _ _ _ _ _ _ _ _ _ _

def signed (s g d e b m _h z _t c : ℕ) : Term := term g d e b m z (c*s^z)

theorem signed_ev (s g d e b m h z t c : ℕ) (hl : legal g d e b m h z t c = true) :
    val (signed s g d e b m h z t c) = twist s (Finite.mono g d e b m h z t c) := by
  simp only [legal, beq_iff_eq, Nat.add_eq_zero_iff] at hl
  rw [signed,← twist_term]
  simp [val,base,term,Finite.mono,hl]
  ring

theorem ev_signed (s : ℕ) {xs : List ℕ} (h : xs.all (Finite.decode legal) = true) :
    ev (xs.map (Finite.decode (signed s))) = twist s (Finite.polynomial xs) := by
  induction xs with
  | nil => simp [ev,Finite.polynomial]
  | cons x xs ih =>
    simp only [List.all_cons,Bool.and_eq_true] at h
    have he : val (Finite.decode (signed s) x) = twist s (Finite.decode Finite.mono x) :=
      signed_ev _ _ _ _ _ _ _ _ _ _ h.1
    change val _ + ev (xs.map (Finite.decode (signed s))) =
      twist s (Finite.decode Finite.mono x + Finite.polynomial xs)
    rw [he,ih h.2,map_add]

end Turns.Reversal.Poles.Secondary.Trans
