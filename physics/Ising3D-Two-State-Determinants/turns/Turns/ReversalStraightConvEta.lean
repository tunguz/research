import Turns.ReversalStraightFirstFaceLinear
import Turns.ReversalProjectionRows

/-!
# Extracting the first variation before projecting a row

The inner parameter η crosses α and s by transposition, then the finite
phase algebra by coefficientwise lifting, then the t series by another
transposition. The outer Y series remains unchanged throughout this
coefficient-ring map. In particular we can pass the formal logarithm
through it before applying the first-variation identity.
-/

noncomputable section
namespace Turns.Reversal.Straight.First.Face.Linear
open PowerSeries ProjectionMoments ProjectionMoments.Pole RepeatDegree
open Turns.Projection

variable {R : Type*} [CommRing R]

private def pushEta (R : Type*) [CommRing R] :
    Explicit.A (R⟦X⟧⟦X⟧) →+* (Explicit.A (R⟦X⟧))⟦X⟧ :=
  (transpose (R⟦X⟧⟦X⟧)).comp (PowerSeries.map (transpose R⟦X⟧))

private def moveEta (R : Type*) [CommRing R] :
    ProjectionMoments.First (Explicit.A (R⟦X⟧⟦X⟧)) →+*
      (ProjectionMoments.First (Explicit.A (R⟦X⟧)))⟦X⟧ :=
  (transpose (Phases (Explicit.A (R⟦X⟧)))).comp
    (PowerSeries.map ((Pole.lift (Explicit.A (R⟦X⟧))).comp (Jet.pm (pushEta R))))

/-- Take the coefficient of ηᵏ while retaining the complete remaining row. -/
def eta (k : ℕ) :
    Double (Explicit.A (R⟦X⟧⟦X⟧)) →+ Double (Explicit.A (R⟦X⟧)) :=
  (coeff k).toAddMonoidHom.comp
    (((transpose _).comp (PowerSeries.map (moveEta R))).toAddMonoidHom)

private lemma eta_apply (F : Double (Explicit.A (R⟦X⟧⟦X⟧))) (k : ℕ) :
    eta k F = coeff k (transpose _ (PowerSeries.map (moveEta R) F)) := rfl

theorem eta_coeff (F : Double (Explicit.A (R⟦X⟧⟦X⟧))) (k y t : ℕ) (e : Exponents)
    (s a r : ℕ) :
    coeff r (coeff a (coeff s ((coeff t (coeff y (eta k F))).coeff e))) =
      coeff r (coeff k (coeff a (coeff s ((coeff t (coeff y F)).coeff e)))) := by
  simp only [eta_apply,coeff_transpose,coeff_map,moveEta,RingHom.comp_apply,coeff_lift,
    Jet.pm,AddMonoidAlgebra.coeff_mapRingHom,pushEta]

theorem eta_zero (F : Double (Explicit.A (R⟦X⟧⟦X⟧))) :
    eta 0 F = Jet.twice (Jet.pm (Jet.twice constantCoeff)) F := by
  ext1 y
  ext1 t
  apply AddMonoidAlgebra.ext
  ext1 e
  ext1 s
  ext1 a
  ext1 r
  simp only [eta_coeff,Jet.twice,Jet.pm,Jet.sm,coeff_map,
    AddMonoidAlgebra.coeff_mapRingHom,coeff_zero_eq_constantCoeff_apply]

theorem eta_poly [Algebra ℚ R] (F : Double (Explicit.A (R⟦X⟧⟦X⟧)))
    (hc : constantCoeff F = 1) (h : Pole.Poly F) :
    Pole.Poly (eta 1 (logOf F) * eta 0 F) := by
  rw [eta_apply,eta_apply,← log_map _ _ hc,coeff_zero_eq_constantCoeff_apply,
    transpose_constant]
  refine Joint.clear_of _ ?_ (h.map (moveEta R))
  rw [← coeff_zero_eq_constantCoeff_apply,coeff_map,coeff_zero_eq_constantCoeff_apply,
    hc,map_one]

end Turns.Reversal.Straight.First.Face.Linear
