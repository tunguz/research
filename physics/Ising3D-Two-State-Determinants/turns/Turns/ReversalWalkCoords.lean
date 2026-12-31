import Turns.Walk
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! # Integral invariant coordinates for uniform two-state walks -/

noncomputable section
namespace Turns.Reversal
open Walk

abbrev Poly := MvPolynomial (Fin 9) ℤ

def wt (i : Fin 9) : ℕ := if i.val < 3 then 1 else 2

variable {R : Type*} [CommRing R]

/-- The three traces, three determinants and three mixed traces in that order. -/
def coords (A B C : Mat R) : Fin 9 → R :=
  ![A.trace, B.trace, C.trace, A.det, B.det, C.det, (A * B).trace, (A * C).trace, (B * C).trace]

/-- Straight, perpendicular and reversing transitions have labels 0, 1 and 2. -/
def letter (A B C : Mat R) : Fin 3 → Mat R := ![A, B, C]

end Turns.Reversal
