import Turns.ReversalPolesInputs

/-! # Secondary initial forms and elimination targets in characteristic three -/
noncomputable section
namespace Turns.Reversal.Poles.Secondary
open MvPolynomial

/-- Variables G,D,E,B,M,H,Z,T. The two unused indices H,T let us
reuse the same packing as for the primary checks. -/
def weight (j : Fin 8) : ℕ := if j = 2 ∨ j = 5 ∨ j = 7 then 2 else 1

def substitute (q : ℤ) : Fin 8 → Poly :=
  ![1+X 4, X 3, 2*(X 4-1), X 1, X 2, X 0,
     2*(X 4^2-1)+X 4-X 1, -C (q : ZMod 3)*X 6]

def initial (R : ℕ → Poly) (q : ℤ) (n : ℕ) : Poly :=
  weightedHomogeneousComponent weight (n / Residue.rootExponent n / 2)
    (eval₂Hom C (substitute q) (row R n))

def generator (R : ℕ → Poly) (q : ℤ) (n : ℕ) : Poly :=
  initial R q n - C (rhs q n) * X 6 ^ (n / Residue.rootExponent n / 2)

def Valid (q : ℤ) (n : ℕ) : Prop := active n ∧ n ≠ 18 ∧ (q ≠ 0 ∨ n ≠ 4)

def rowIdeal (R : ℕ → Poly) (q : ℤ) : Ideal Poly :=
  Ideal.span {f | ∃ n, Valid q n ∧ f = generator R q n}

structure Checks (R : ℕ → Poly) : Prop where
  plus : ∃ k : ℕ, X 6 ^ k ∈ rowIdeal R 1
  minus : ∃ k : ℕ, X 6 ^ k ∈ rowIdeal R (-1)
  g : ∃ k : ℕ, X 0 ^ k ∈ rowIdeal R 0
  diff : ∃ k : ℕ, (X 1 - X 4) ^ k ∈ rowIdeal R 0
  e : ∃ k : ℕ, X 2 ^ k ∈ rowIdeal R 0

end Turns.Reversal.Poles.Secondary
