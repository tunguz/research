import Turns.CycleRowOrbitDefs

/-!
# Rotation of rooted words and the period-three locus

After turning a word by two steps, reset its first ray to the root. The
third power fixes exactly the words built by twisting and repeating a
six-step segment. Its endpoint ray has positive sign because three is odd.
-/

namespace Turns.CycleRow.Nine
open Walk Function

def move (a : Ray) (i : State) : State :=
  ((i.1.1 - a.1, i.1.2 == a.2), i.2)

def turn (b : Fin 18) (w : Word 18) : Word 18 :=
  fun j => move (w b).1 (w (j+b))

def rot := turn 2

theorem turn_root (w : Word 18) (b : Fin 18) : rootedWord (turn b w) := by
  simp [rootedWord, turn, move]

theorem turn_comp (w : Word 18) (a b : Fin 18) :
    turn a (turn b w) = turn (a+b) w := by
  have hm : ∀ u v i, move (move u v).1 (move u i) = move v.1 i := by decide +kernel
  funext i
  simp only [turn, hm, add_assoc]

theorem rot_three (w : Word 18) : rot^[3] w = turn 6 w := by
  simp only [rot, iterate_succ_apply, iterate_zero_apply, turn_comp]
  rfl

theorem rot_nine {w : Word 18} (hw : rootedWord w) : rot^[9] w = w := by
  have h : rot^[9] w = turn 0 w := by
    simp only [rot, iterate_succ_apply, iterate_zero_apply, turn_comp]
    rfl
  rw [h]
  funext j
  have hm : ∀ i, move (0,true) i = i := by decide
  unfold rootedWord at hw
  simp only [turn, hw, add_zero, hm]

def cut (i : Fin 18) : Fin 6 := Fin.ofNat 6 i.val
def off (i : Fin 18) : Fin 3 := Fin.ofNat 3 (i.val / 6)
def embed (i : Fin 6) : Fin 18 := i.castLE (by decide)
def first (w : Word 18) : Word 6 := w ∘ embed

def repeatWord (a : Fin 3) (w : Word 6) : Word 18 :=
  fun i => shift (off i * a) (w (cut i))

theorem shift_zero : ∀ i, shift 0 i = i := by decide
theorem shift_shift : ∀ a b i, shift a (shift b i) = shift (a+b) i := by decide

theorem first_repeat (a : Fin 3) (w : Word 6) : first (repeatWord a w) = w := by
  have h : ∀ i, off (embed i) = 0 ∧ cut (embed i) = i := by decide
  funext j
  simp only [first, Function.comp_apply, repeatWord, (h j).1, (h j).2, zero_mul, shift_zero]

theorem repeat_root {w : Word 6} (h : rootedWord w) (a : Fin 3) :
    rootedWord (repeatWord a w) := by
  change (shift (0 * a) (w 0)).1 = _
  rw [zero_mul, shift_zero]
  exact h

theorem repeat_six {w : Word 6} (h : rootedWord w) (a : Fin 3) :
    (repeatWord a w 6).1 = (a,true) := by
  change (shift (1 * a) (w 0)).1 = _
  unfold rootedWord at h
  simp [shift,h]

theorem repeat_fixed {w : Word 6} (h : rootedWord w) (a : Fin 3) :
    rot^[3] (repeatWord a w) = repeatWord a w := by
  have hm : ∀ a b i, move (a,true) (shift ((b+1)*a) i) = shift (b*a) i := by decide +kernel
  have ht : ∀ i, off (i+6) = off i + 1 ∧ cut (i+6) = cut i := by decide
  rw [rot_three]
  funext i
  rw [turn, repeat_six h]
  simp only [repeatWord, (ht i).1, (ht i).2, hm]

theorem fixed_repeat {w : Word 18} (h : rot^[3] w = w) :
    repeatWord (w 6).1.1 (first w) = w := by
  rw [rot_three] at h
  have he (i : Fin 18) : move (w 6).1 (w (i+6)) = w i := congrFun h i
  have hs : ∀ a i, move a (move a (move a i)) = i → a.2 = true := by decide +kernel
  have hp := hs (w 6).1 (w 0) (by
    rw [show (0:Fin 18) = (12 + 6) by decide, he 12]
    exact (congrArg (move (w 6).1) (he 6)).trans (he 0))
  have hi : ∀ a i, shift a (move (a,true) i) = i := by decide +kernel
  have hw (i : Fin 18) : shift (w 6).1.1 (w i) = w (i+6) := by
    rw [← he i, show (w 6).1 = ((w 6).1.1,true) from Prod.ext rfl hp, hi]
  have ht : ∀ i, i = embed (cut i) ∧ off i = 0 ∨ i = embed (cut i) + 6 ∧ off i = 1 ∨
      i = embed (cut i) + 6 + 6 ∧ off i = 2 := by decide
  funext i
  simp only [repeatWord, first, Function.comp_apply]
  rcases ht i with ⟨hi,hj⟩|⟨hi,hj⟩|⟨hi,hj⟩
  · rw [hj, zero_mul, shift_zero, ← hi]
  · rw [hj, one_mul, hw, ← hi]
  · have hd : ∀ a : Fin 3, 2*a = a+a := by decide
    rw [hj, hd, ← shift_shift, hw, hw, ← hi]

end Turns.CycleRow.Nine
