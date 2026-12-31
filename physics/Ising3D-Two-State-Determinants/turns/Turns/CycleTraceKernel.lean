import Turns.CycleTraceWord
import Turns.CycleTraceAxis
import Turns.CyclicRays

/-!
# Integral Laurent polynomials for a rooted trace

The outer polynomial variable is Δ and the inner one is τ. The slow straight
parameter δ is the formal series variable. The marked letter carries t∂t,
which does not differentiate δ. On G this derivative is G + G² − 2G/τ.
On δ-degree d of V it is (d+1) times the signed-ray power sum.
-/

noncomputable section

namespace Turns.Leading.TraceWord

open scoped Polynomial LaurentPolynomial PowerSeries
open Finset

abbrev Phase := Polynomial (Polynomial ℤ)

def slowV : Phase⟦X⟧ :=
  PowerSeries.mk (CyclicRays.coeffV (Polynomial.C Polynomial.X) Polynomial.X)

def markedV : Phase⟦X⟧ :=
  PowerSeries.mk fun d => ((d+1 : ℕ) : Phase) * (PowerSeries.coeff d slowV + 2)

def slowPart (dagger : Bool) (m d : ℕ) : Phase :=
  PowerSeries.coeff d
    (if dagger then markedV * slowV ^ (m-1) else slowV ^ m)

def axisPart (dagger : Bool) (n m : ℕ) : ℤ[T;T⁻¹] :=
  if dagger then axisCTDeriv ℤ n m else axisCT ℤ n m

def integrate (dagger : Bool) (n : ℕ) (p : Phase) : ℤ[T;T⁻¹] :=
  p.sum (fun m c => (Polynomial.toLaurent c) * axisPart dagger n m)

variable {n : ℕ}

def fastRoot (w : Word n) (j : Fin 3) := decide (w 0 = .inl j)
def slowRoot (w : Word n) (j : Fin 3) := decide (w 0 = .inr j)

def axisKernel (w : Word n) (j : Fin 3) (d : ℕ) : ℤ[T;T⁻¹] :=
  integrate (fastRoot w j) (a w j) (slowPart (slowRoot w j) (b w j) d)

def kernel (i : Index) : ℤ[T;T⁻¹] :=
  ∏ j, axisKernel i.2.1.val j (i.2.2 j)

def bound (w : Word n) (j : Fin 3) : ℕ :=
  (a w j - 1) + (fastRoot w j).toNat

end Turns.Leading.TraceWord
