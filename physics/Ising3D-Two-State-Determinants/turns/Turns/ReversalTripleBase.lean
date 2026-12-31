import Turns.ReversalTripleData

/-! # Exact rows on the repeated-root locus with p = E = q = 0 -/

namespace Turns.ReversalTriple.Exact

def orders : List ℕ := [4,6,8,10,12]
def higher : List ℕ := [6,8,10,12]

def L : ℕ → Sparse.Poly
  | 4 => C4
  | 6 => C6
  | 8 => C8
  | 10 => C10
  | 12 => C12
  | _ => []

variable {K : Type*} [Field K] [CharZero K]

def point (x U V Y : K) : Axis.Var → K
  | .a => x
  | .x => U
  | .y => V
  | .z => Y
  | .d => 0
  | .H => 0

noncomputable def row (x U V : K) (n : ℕ) : K :=
  MvPolynomial.aeval (point x U V 0) (Sparse.ev (L n))

end Turns.ReversalTriple.Exact
