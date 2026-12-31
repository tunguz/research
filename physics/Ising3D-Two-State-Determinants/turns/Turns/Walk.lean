import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases

noncomputable section
namespace Turns.Walk
open Matrix

abbrev Ray := Fin 3 × Bool
abbrev Site := Fin 3 → ℤ
abbrev State := Ray × Fin 2
abbrev Mat (R : Type*) := Matrix (Fin 2) (Fin 2) R
abbrev Blocks (R : Type*) := Ray → Ray → Mat R
abbrev Laurent (R : Type*) [Semiring R] := AddMonoidAlgebra R Site

def rev (u : Ray) : Ray := (u.1, !u.2)

def step (u : Ray) : Site :=
  fun j => if j = u.1 then (if u.2 then 1 else -1) else 0

variable {R : Type*} [CommRing R]

def rule (A C : Mat R) (B : Blocks R) : Blocks R :=
  fun u v => if u = v then A else if rev u = v then C else B u v

def symbol (T : Blocks R) : Matrix State State (Laurent R) :=
  Matrix.of fun i j => AddMonoidAlgebra.single (step i.1) (T i.1 j.1 i.2 j.2)

def moment (T : Blocks R) (n : ℕ) : R :=
  ((symbol T ^ n).trace.coeff) 0

def walks (T : Blocks R) : ℕ → State → State → Site → R
  | 0, i, j, d => if i = j ∧ d = 0 then 1 else 0
  | n + 1, i, j, d =>
    ∑ k : State, T i.1 k.1 i.2 k.2 * walks T n k j (-step i.1 + d)
