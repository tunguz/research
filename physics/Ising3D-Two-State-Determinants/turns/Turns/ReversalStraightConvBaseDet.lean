import Turns.ReversalStraightConvEta
import Turns.ReversalProjectionMomentsHomogeneous

/-!
# The η-constant term of the marked straight determinant

Specializing η to zero removes the parameters p, E and q but leaves the
inner radial variable intact. Two further coefficient identities track
the grading marker and the positive phase generators through the lift.
-/

noncomputable section
namespace Turns.Reversal.Straight.First.Face.Linear
open PowerSeries ProjectionMoments ProjectionMoments.Pole
open Turns.Projection

variable {R : Type*} [CommRing R]

def prodDet (p E q : R) : Double (Explicit.A (R⟦X⟧⟦X⟧)) :=
  graded (Explicit.family 1 0 (C X) 0 (X * C (C p)) (X * C (C E)) (X * C (C q)))

theorem zero_det (p E q : R) :
    eta 0 (prodDet p E q) = graded (Explicit.family (R:=R⟦X⟧) 1 0 X 0 0 0 0) := by
  rw [prodDet,eta_zero,Jet.graded_map,Jet.family_map]
  simp

theorem scalar_phi_X : Input.Formula.scalar (φ R) X = C X := by
  change C (Pole.lift R (const X)) = _
  congr 1
  ext1 n
  ext e
  rw [coeff_lift,const,AddMonoidAlgebra.coeff_single,Finsupp.single_apply,coeff_X]
  rw [show (1 : Phases R) = AddMonoidAlgebra.single 0 1 by rfl]
  split_ifs <;> simp_all [coeff_X, AddMonoidAlgebra.coeff_single]

theorem phi_V (i : Fin 3) : φ R (V i) = C (C (V i)) := by
  change C (Pole.lift R (V i)) = _
  congr 1
  ext1 n
  ext e
  rw [coeff_lift, V, V, AddMonoidAlgebra.coeff_single, coeff_C, Finsupp.single_apply]
  split_ifs <;> simp_all [coeff_one, AddMonoidAlgebra.coeff_single]

end Turns.Reversal.Straight.First.Face.Linear
