import Turns.ReversalSharedUbRows
import Turns.ReversalSharedUbDiff

/-! Linear forms for the finite tropical obstruction in the unit-b chart. -/
namespace Turns.Reversal.Ub.Trop

structure Lin where
  d : ℤ
  t : ℤ
  r : ℤ
  j : ℤ
  g : ℤ
  f : ℤ
  y : ℤ
  deriving DecidableEq, Repr

structure Pt where
  d : ℝ
  t : ℝ
  r : ℝ
  j : ℝ
  g : ℝ
  f : ℝ
  y : ℝ

def Lin.eval (m : Lin) (p : Pt) : ℝ :=
  m.d*p.d + m.t*p.t + m.r*p.r + m.j*p.j + m.g*p.g + m.f*p.f + m.y*p.y

def Pos (p : Pt) : Prop :=
  0 < p.d ∧ 0 < p.t ∧ 0 < p.r ∧ 0 < p.j ∧ 0 < p.g

def Balanced (p : Pt) (l : List Lin) : Prop :=
  ∀ m ∈ l, ∃ n ∈ l, n ≠ m ∧ n.eval p ≤ m.eval p

structure Term where
  c : ℤ
  d : ℕ
  t : ℕ
  r : ℕ
  j : ℕ
  f : ℕ
  y : ℕ
  deriving DecidableEq

def Term.eval {K : Type*} [NormedField K] (m : Term) (d t r j f y : K) : K :=
  (m.c:K) * d^m.d * t^m.t * r^m.r * j^m.j * f^m.f * y^m.y

def ordAux : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, c => if c % 3 = 0 then ordAux k (c / 3) + 1 else 0

def ord (c : ℤ) := ordAux 60 c.natAbs

def Term.lin (m : Term) : Lin :=
  ⟨m.d,m.t,m.r,m.j,ord m.c,m.f,m.y⟩

def Term.valid (m : Term) : Bool := decide (m.c ≠ 0 ∧ ord m.c < 60 ∧
   (m.f = 0 ∧ m.y = 0 ∨ m.d = 0 ∧ m.t = 0 ∧ m.r = 0 ∧ m.j = 0))

end Turns.Reversal.Ub.Trop
