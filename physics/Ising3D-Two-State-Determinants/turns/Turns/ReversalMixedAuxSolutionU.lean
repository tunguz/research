import Turns.ReversalMixedAuxSolutionSum
import Turns.ReversalMixedCoeffFormal
import Turns.ReversalMixedMatch

/-! # Formal parameter rows on the auxiliary axis -/
noncomputable section
namespace Turns.ReversalMixed.Implicit
open Reversal.Poles PowerSeries
open Finset.HasAntidiagonal

variable {R : Type*} [CommRing R]

def axisP (x z : R) : Tri R →+* Polynomial R :=
  (Polynomial.mapRingHom (Polynomial.evalRingHom x)).comp
    (Polynomial.mapRingHom (Polynomial.mapRingHom (Polynomial.evalRingHom z)))

def axisSub (x z : R) (Y : R⟦X⟧) : Tri R →+* R⟦X⟧ :=
  (subst (C x) Y (C z)).comp
    (Polynomial.mapRingHom (Polynomial.mapRingHom (Polynomial.mapRingHom C)))

theorem axisSub_eq_formal (x z : R) (Y : R⟦X⟧) :
    axisSub x z Y = formalSubst (1+C z) (2+Y) (1+C x) := by
  simp only [formalSubst,add_sub_cancel_left]
  rfl

variable {K : Type*} [NormedField K] [IsUltrametricDist K] [CharZero K]

def axisU (x z : integers K) (Y : (integers K)⟦X⟧) (i : ℕ × ℕ) (j : ℕ) :
    (integers K)⟦X⟧ :=
  Projection.Mixed.slice j (PowerSeries.map (axisSub x z Y)
    (coeffSeries (integers K).subtype 1 (i.1,i.2,0)))

end Turns.ReversalMixed.Implicit
