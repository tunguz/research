import Turns.ReversalStraightResonanceCore
import Turns.ReversalStraightResonanceEval

/-! # The frozen row of the divided projected logarithm -/
noncomputable section
namespace Turns.Reversal.Straight.Mark.Frozen
open scoped Polynomial
variable {K : Type*} [Field K]

def logScale (K : Type*) [Field K] (j : ℕ) := (-1 : K)^(j+1) / (j:K)

def divided (N : ℕ) (F : Rep K[X]) :=
  logSum N (fun j => Polynomial.C (logScale K j / 3)) F

def delta {A : Type*} [AddGroup A] (F : Option K → A) :=
  F (some 0) - F (some 1)

/-- The active mask for the row Jᵣ is the initial interval of size r.
For a fixed negative exponent on axis i, only r ≤ i contributes. -/
def singleFixed (K : Type*) [Field K] (N : ℕ) (i : Fin 3) : Rep K[X] :=
  let j : Fin 3 := if i = 0 then 1 else 0
  let k : Fin 3 := if i = 2 then 1 else 2
  let F := fun p q : Option K => divided N (firstDet i j k p q)
  F none none + (if i = 0 then 0 else 6 * delta (fun p => F p none)) +
    (if i = 2 then 12 * delta (fun p => delta (F p)) else 0)

def pairFixed (K : Type*) [Field K] (N : ℕ) (i j k : Fin 3) : Rep K[X] :=
  let F := fun p : Option K => divided N (secondDet i j k p)
  F none + (if k = 0 then 6 * delta F else 0)

end Turns.Reversal.Straight.Mark.Frozen
