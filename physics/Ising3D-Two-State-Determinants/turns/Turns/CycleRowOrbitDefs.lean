import Turns.CycleRowOrbitLine

/-! # Rooted words and their three possible twists -/
noncomputable section
namespace Turns.CycleRow.Nine
open Walk

abbrev Word (n : ℕ) := Fin n → State

def rootedWord {n : ℕ} [NeZero n] (w : Word n) : Prop := (w 0).1 = (0,true)

instance {n : ℕ} [NeZero n] : DecidablePred (rootedWord (n := n)) :=
  fun w => inferInstanceAs (Decidable ((w 0).1 = (0,true)))

def shift (a : Fin 3) (i : State) : State := ((i.1.1 + a, i.1.2), i.2)

variable {R : Type*} [CommRing R]

def wt {n : ℕ} [NeZero n] (T : Blocks R) (a : Fin 3) (w : Word n) : R :=
  ∏ i, let j := if i + 1 = 0 then shift a (w 0) else w (i+1)
       T (w i).1 j.1 (w i).2 j.2

def wtCT {n : ℕ} [NeZero n] (T : Blocks R) (a : Fin 3) (w : Word n) : R :=
  if (if a = 0 then ∑ i, step (w i).1 = 0
      else ∑ i, (if (w i).1.2 then (1 : ℤ) else -1) = 0) then wt T a w else 0

end Turns.CycleRow.Nine
