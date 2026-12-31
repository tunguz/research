import Turns.CyclicDescent
import Turns.Residue

/-!
# Finite trace interface for the cyclic valuation split

The modulus for the divided row is three *after* exact division. This
interface uses lifts of the trace rows and an explicit division identity.
-/

namespace Turns.CycleResidue

open Residue

variable {O : Type*} [CommRing O] {K : Type*} [Field K] [CharP K 3]

/-- Coordinates of the two-state cyclic family with equal off-diagonal entries. -/
structure Coordinates (p : Fin 7 → O) (i : O) (z : Var → O) : Prop where
  hi : i ^ 2 = -1
  h0 : p 0 = z .a + i * z .b
  h1 : p 1 = z .a - i * z .b
  h2 : p 2 = (1-i) * z .c
  h3 : p 3 = (1+i) * z .c
  h4 : p 4 = z .x + i * z .y
  h5 : p 5 = z .x - i * z .y
  h6 : p 6 ^ 2 = z .d

/-- The 11 reductions before elimination of the degree-six row. -/
def TraceRows (ρ : O →+* K) (rows : ℕ → Poly) (p : Fin 7 → O) (z : Var → O) : Prop :=
  ∃ T : ℕ → O, ∃ U : O,
    (∀ n, active 0 n → 6 * T n = Walk.moment (CyclicDescent.model p) n) ∧
    3 * U = T 18 - T 6 ^ 3 ∧
    ∀ n, active 0 n →
      (atPoint (ρ ∘ z) (row rows n)) ^ rootExponent n = ρ (if n = 18 then U else T n)

end Turns.CycleResidue
