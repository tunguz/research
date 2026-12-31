import Turns.ReversalStraightResonanceInputs

/-! # The active-mask expansion at ρ = 0 -/
noncomputable section
namespace Turns.Reversal.Straight.Mark.Frozen
open scoped Polynomial
variable {R : Type*} [CommRing R]

def pole (i : Fin 3) (p : Option R) : Rep R :=
  match p with
  | none => axis i (-1)
  | some _ => 0

def frozen (x : R) (p q r : Option R) : Rep R :=
  Tensor.Resonance.core (param 0) (param 1) (param 2) (param 3) (param 4) tau (C x)
    (pole 0 p) (pole 1 q) (pole 2 r) (C (shift p)) (C (shift q)) (C (shift r))

variable {K : Type*} [Field K]

def frozenLog (N : ℕ) (p q r : Option K) : Rep K[X] :=
  divided N (frozen Polynomial.X (p.map Polynomial.C) (q.map Polynomial.C)
    (r.map Polynomial.C))

def differences (N : ℕ) (k : ℕ) : Rep K[X] :=
  let F := frozenLog (K:=K) N
  match k with
  | 0 => F none none none
  | 1 => 6 * delta (fun p => F p none none)
  | 2 => 12 * delta (fun p => delta (fun q => F p q none))
  | _ => 8 * delta (fun p => delta (fun q => delta (F p q)))

def fullRow (K : Type*) [Field K] (N : ℕ) : Rep K[X] :=
  ∑ k ∈ Finset.range 4, differences N k

end Turns.Reversal.Straight.Mark.Frozen
