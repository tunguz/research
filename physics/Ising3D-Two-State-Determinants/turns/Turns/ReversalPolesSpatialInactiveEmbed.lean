import Turns.ReversalRepeatDegreeBase
import Turns.ReversalProjectionMomentsCost

/-! # Independent Laurent phases of the three inactive axes -/

noncomputable section
namespace Turns.Reversal.Straight.Flux
open PowerSeries RepeatDegree
open ProjectionMoments (Exponents Phases)

def axisHom (i : Fin 3) : ℤ →+ Exponents where
  toFun r := ![(r,0,0),(0,r,0),(0,0,r)] i
  map_zero' := by fin_cases i <;> rfl
  map_add' a b := by fin_cases i <;> rfl

theorem axisHom_one (i : Fin 3) : axisHom i 1 = ProjectionMoments.axis i := rfl

theorem axisHom_neg_one (i : Fin 3) : axisHom i (-1) = -ProjectionMoments.axis i := by
  rw [map_neg, axisHom_one]

def embed (K : Type*) [CommRing K] (i : Fin 3) : AxisSeries K →+* (Phases K)⟦X⟧ :=
  PowerSeries.map (AddMonoidAlgebra.mapDomainRingHom K (axisHom i))

def project {K : Type*} [CommRing K] (r : ℤ) (f : AxisSeries K) : K⟦X⟧ :=
  PowerSeries.mk fun i => (coeff i f).coeff r

end Turns.Reversal.Straight.Flux
