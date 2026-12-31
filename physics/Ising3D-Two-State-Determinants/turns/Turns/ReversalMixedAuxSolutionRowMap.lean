import Turns.ReversalMixedAuxSolutionRowTensor

/-!
# Laurent projection at the origin of the ρ coordinate

Project the two inactive axes to 1 and retain the first Laurent
exponent. Taking the negative powers of this last phase commutes with
taking the constant terms of both formal moment markers.
-/
noncomputable section
namespace Turns.ReversalMixed.Axis
open PowerSeries Turns.Reversal.ProjectionMoments
open Turns.RepeatDegree Projection.Jet
open AddMonoidAlgebra (single)
variable {R S : Type*} [CommRing R] [CommRing S]

def lower (R : Type*) [CommRing R] : Phases (Scale.Base R) →+* LaurentPolynomial R :=
  (AddMonoidAlgebra.mapDomainRingHom R (AddMonoidHom.fst ℤ (ℤ × ℤ))).comp
    (AddMonoidAlgebra.mapRingHom Exponents (Scale.cc R))

theorem lower_single (e : Exponents) (a : Scale.Base R) :
    lower R (single e a) = single e.1 (Scale.cc R a) := by
  rw [lower,RingHom.comp_apply,AddMonoidAlgebra.mapRingHom_single]
  exact AddMonoidAlgebra.mapDomain_single (f := AddMonoidHom.fst ℤ (ℤ × ℤ))

theorem first_projection (F : Phases (Scale.Base R)) :
    Scale.cc R (active (omegaSeries R⟦X⟧) (xi R⟦X⟧) F 1) = project (lower R F) := by
  let t := Pole.T (xi R⟦X⟧) (omegaSeries R⟦X⟧) (omegaSeries R⟦X⟧)
  change Scale.cc R (t F) = project (lower R F)
  induction F using AddMonoidAlgebra.induction_linear with
  | zero => simp [project]
  | add a b ha hb => rw [map_add,map_add,map_add,project_add,ha,hb]
  | single e a =>
    rw [lower_single,project_single]
    dsimp only [t]
    rw [Pole.T_single,xi_eq]
    split <;> simp [Scale.cc_omega]

abbrev reduced (R : Type*) [CommRing R] : Phases (Scale.Base R)⟦X⟧ →+*
    (LaurentPolynomial R)⟦X⟧⟦X⟧ :=
  (twice (lower R)).comp (Pole.φ _)

theorem reduced_single (e : Exponents) (a : (Scale.Base R)⟦X⟧) :
    reduced R (single e a) =
      C (PowerSeries.map (LaurentPolynomial.C.comp (Scale.cc R)) a) *
        C (C (LaurentPolynomial.T e.1)) := by
  rw [reduced,RingHom.comp_apply,Pole.φ,RingHom.comp_apply,
    Pole.lift,AddMonoidAlgebra.liftNCRingHom_single,twice,sm,map_C,map_mul,map_mul]
  congr 2
  · ext1 n
    rw [sm,coeff_map,coeff_map,coeff_map]
    exact lower_single 0 _
  · change PowerSeries.map (lower R) (C (single e 1)) = _
    rw [map_C,lower_single,map_one]
    rfl

theorem reduced_scalar (a : (Scale.Base R)⟦X⟧) :
    Input.Formula.scalar (reduced R) a = C (PowerSeries.map (LaurentPolynomial.C.comp (Scale.cc R)) a) := by
  change reduced R (single 0 a) = _
  rw [reduced_single]
  change _ * C (C (LaurentPolynomial.T 0)) = _
  simp

theorem reduced_V (i : Fin 3) :
    reduced R (V i) = C (C (LaurentPolynomial.T (axis i).1)) := by
  rw [V,reduced_single,map_one,map_one,one_mul]

theorem reduced_W (i : Fin 3) :
    reduced R (W i) = C (C (LaurentPolynomial.T (-(axis i).1))) := by
  rw [W,reduced_single,map_one,map_one,one_mul]
  rfl

end Turns.ReversalMixed.Axis
