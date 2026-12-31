import Turns.Residue
import Turns.CycleFiniteKronecker

/-!
# Homogeneous Kronecker encoding of cyclic residue certificates

Weight determines the exponent of a. In weights at most 24, the other
five exponents are recoverable from a single base-25 key. Every equality
is checked in natural polynomials first, with a separate coefficientwise
reduction into the polynomial ring over the field of three elements.
-/

namespace Turns.CycleFinite
open Residue MvPolynomial

/-- A batch of k+1 terms or the sum of two such tables. -/
inductive Data
  | batch (k word : ℕ)
  | sum (p q : Data)

structure Exp where
  a : ℕ
  b : ℕ
  x : ℕ
  y : ℕ
  c : ℕ
  d : ℕ

def weight (e : Exp) := e.a + e.b + e.x + e.y + e.c + 2*e.d

def code (e : Exp) := e.b + 25*e.x + 625*e.y + 15625*e.c + 390625*e.d

def decode (j k : ℕ) : Exp :=
  let b := k%25
  let x := k/25%25
  let y := k/625%25
  let c := k/15625%25
  let d := k/390625
  ⟨j - (b+x+y+c+2*d), b, x, y, c, d⟩

noncomputable section

def term (e : Exp) : Poly :=
  X .a ^ e.a * X .b ^ e.b * X .x ^ e.x * X .y ^ e.y * X .c ^ e.c * X .d ^ e.d

/-- Every summand has the same weight. No hypotheses on distinct keys. -/
inductive Encoded (j : ℕ) : Polynomial ℕ → Poly → Prop
  | zero : Encoded j 0 0
  | atom (v : ℕ) (e : Exp) (h : weight e = j) :
      Encoded j (Polynomial.monomial (code e) v) ((v : Poly) * term e)
  | add {P Q p q} : Encoded j P p → Encoded j Q q → Encoded j (P+Q) (p+q)

end
end Turns.CycleFinite
