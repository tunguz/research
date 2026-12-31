import Turns.ReversalPolesOldPoly
import Turns.ReversalPolesOldWave
import Turns.ReversalPolesOldValid
import Turns.ReversalPolesRead
import Turns.ReversalProjectionProjectHighRows
import Turns.ReversalStraightSubstitute

/-! # The two parts of a monomial in the finite transformed logarithm -/
noncomputable section
namespace Turns.Reversal.Straight.Flux
open Infinity Infinity.Jet
open scoped LaurentPolynomial
variable (K : Type*) [NormedField K] [CharZero K]

open MvPolynomial in
def block (d : Exp) : MvPolynomial (Fin 6) K :=
  X 3^d 3 * (X 4^d 4 *
    (X 1^d 1 *
      (C (2:K)⁻¹*(X 0-C 8*X 5*X 1))^d 0 *
      (X 2-C 2*X 3+C 4*X 5*X 1)^d 2))

def floorExp (u : Index) : Exp := ![u 0,u 1,u 2,u 3,u 4,u 5]

def waveIndex (u : Index) : ℤ :=
  ((∑ j : Fin 3, u (wi j) : ℕ) : ℤ) + (pitch u).1 + (pitch u).2.1 + (pitch u).2.2

def core (f : Jet.Ring K) (u : Index) : Graded (Phase K) :=
  polymap K (block K (floorExp u)) *
    (PowerSeries.C (((x K)⁻¹).val ^ u 6) * Transform.lift (scal K) (x K) (wd u) (f.coeff u))

def jetMono (f : Jet.Ring K) (u : Index) : Graded (Phase K) :=
  core K f u * PowerSeries.C (HahnSeries.single (waveIndex u) (wave K u))

def lane (m : ℕ) (u : Index) (a : Extra) (b : Exp) (n : ℕ) (F : Graded (Phase K)) : K :=
  if 2*activeCount m a ≤ b 5 then
    (Mark.Projection.factor m : K) * ((∏ j, phaseWeight m u a j : ℤ) : K) *
    peek F (b 5 - 2*activeCount m a)
      (pick n b 0 0 + 2*(activeCount m a:ℤ) - 2*(waveCount m a:ℤ)) 0 b
  else 0

end Turns.Reversal.Straight.Flux
