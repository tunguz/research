import Turns.PressurePackedOps
import Turns.PressureSubgraphDigit

/-!
# Transfer along a sequence of edges

Each vertex has a label and occupies the slot obtained by reducing its label
modulo the table width. A slot may be reassigned to a fresh vertex. In that
case we project to its even part before the assignment.
-/

namespace Turns.Pressure.Sweep

open Finset Packed

variable {α : Type} [DecidableEq α] (s t : α → ℕ) (n : ℕ)

def load (v : ℕ) (f : ℕ → ℕ) : ℕ → ℕ :=
  fun k ↦ if k = v % n then v else f k

def labels : List α → ℕ → ℕ
  | [] => id
  | e :: l => load n (t e) (load n (s e) (labels l))

def fresh (v : ℕ) (l : List α) : Bool :=
  l.all fun e ↦ s e != v && t e != v

def valid : List α → Bool
  | [] => true
  | e :: l =>
    valid l && !(l.contains e) && s e % n != t e % n &&
    (labels s t n l (s e % n) == s e || fresh s t (s e) l) &&
    (labels s t n l (t e % n) == t e || fresh s t (t e) l)

def refresh (w v : ℕ) (f : ℕ → ℕ) (x : ℕ) : ℕ :=
  if f (v % n) = v then x else x &&& mask w n (v % n)

def run (w b : ℕ) : List α → ℕ
  | [] => 1
  | e :: l =>
    let f := labels s t n l
    let x := refresh n w (s e) f (run w b l)
    let y := refresh n w (t e) (load n (s e) f) x
    bond w n b (s e % n) (t e % n) y

def degree (E : Finset α) (v : ℕ) : ℕ :=
  ∑ e ∈ E, ((if s e = v then 1 else 0) + if t e = v then 1 else 0)

def EvenSet (E : Finset α) : Prop := ∀ v, Even (degree s t E v)

def Match (f : ℕ → ℕ) (i : ℕ) (E : Finset α) : Prop :=
  ∀ v, Even (degree s t E v) ↔ ¬(f (v % n) = v ∧ i.testBit (v % n) = true)

end Turns.Pressure.Sweep
