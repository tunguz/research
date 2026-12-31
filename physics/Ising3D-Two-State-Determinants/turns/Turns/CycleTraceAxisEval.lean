import Turns.CycleTraceRootWord
import Turns.CycleTransformDefs

/-! Axis evaluation of a polynomial in τ and Δ, with a marked fast factor. -/
noncomputable section
namespace Turns.Leading.TraceWord.Phase

open PowerSeries CycleSeries

variable (R : Type*) [CommRing R] (j : Fin 3)

def delta : S R := (1 - phase R (j,true)) * (1 - phase R (j,false))

def atTau : Polynomial ℤ →+* S R :=
  Polynomial.eval₂RingHom (Int.castRingHom _) (1 - X^2)

def atAxis : Phase →+* S R := Polynomial.eval₂RingHom (atTau R) (delta R j)

theorem atAxis_tau : atAxis R j (Polynomial.C Polynomial.X) = 1 - X^2 := by
  change Polynomial.eval₂ (atTau R) (delta R j) (Polynomial.C Polynomial.X) = _
  rw [Polynomial.eval₂_C]
  exact Polynomial.eval₂_X _ _

theorem atAxis_delta : atAxis R j Polynomial.X = delta R j := Polynomial.eval₂_X _ _

def evaluate (n : ℕ) (dagger : Bool) (p : Phase) : S R :=
  CycleTraceRoot.power (1 + runs (1:R) j) (X * d⁄dX (1 + runs (1:R) j)) n dagger *
    atAxis R j p

theorem phase_prod : phase R (j,true) * phase R (j,false) = X^2 := by
  have hs : Walk.step (j,true) + Walk.step (j,false) = 0 := by
    funext i
    by_cases he : i = j <;> simp [Walk.step, he]
  rw [phase, phase, mul_mul_mul_comm, ← map_mul, AddMonoidAlgebra.single_mul_single, hs,
    mul_one, ← AddMonoidAlgebra.one_def, map_one, mul_one, sq]

end Turns.Leading.TraceWord.Phase
