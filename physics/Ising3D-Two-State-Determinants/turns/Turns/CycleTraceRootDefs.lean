import Turns.CyclicAlgebra
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Pi

/-! # Pointed words in the two-label, three-axis trace -/

namespace Turns.CycleTraceRoot

open CyclicAlgebra

abbrev State := Axis ⊕ Axis
abbrev Word (n : ℕ) := Fin (n+1) → State

def axis : State → Axis := Sum.elim id id

abbrev Root (n : ℕ) := {w : Word n // axis (w 0) = 0}

def rotate (j : Axis) : State → State := Sum.map (· + j) (· + j)

def pointed {R : Type*} [CommRing R] {n : ℕ} (g dg : State → R) (M : Full R)
    (w : Word n) : R :=
  ∏ i, ((if i = 0 then dg (w i) else g (w i)) * M (w i) (w (i+1)))

end Turns.CycleTraceRoot
