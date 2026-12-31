import Turns.ReversalStraightConvBaseDet
import Turns.ReversalStraightConvShift
import Turns.ReversalStraightConvPhase

/-!
# Factoring the entire unperturbed determinant

At amplitude zero the three off-axis corrections vanish identically.
The explicit and residual degrees survive only through the difference
ρ − α in the single-axis factor. No bound on either degree is used.
-/
noncomputable section
namespace Turns.Reversal.Straight.First.Face.Linear
open PowerSeries ProjectionMoments ProjectionMoments.Pole Input.Formula

variable {R : Type*} [CommRing R]

private theorem axis_l (i : Fin 3) :
    Input.Formula.L (Explicit.family (R := R⟦X⟧) 1 0 X 0 0 0 0) (φ _) X i = axisFactor R i := by
  have h (a b : Explicit.A (R⟦X⟧)) :
      ProjectionMoments.const (a-b) =
        ProjectionMoments.const a - ProjectionMoments.const b :=
    map_sub AddMonoidAlgebra.singleZeroRingHom _ _
  simp only [Input.Formula.L, Input.w, Explicit.family, Explicit.val, map_one, one_pow, mul_one,
    map_sub, map_mul, scalar_const, map_add, scalar_phi_X, scalar_phi_C,
    phi_V, axisFactor, h]
  ring

theorem graded_empty :
    graded (Explicit.family (R := R⟦X⟧) 1 0 X 0 0 0 0) =
      axisFactor R 0 * axisFactor R 1 * axisFactor R 2 := by
  let D := Explicit.family (R := R⟦X⟧) 1 0 X 0 0 0 0
  have hB : D.B = 0 := by simp [D, Explicit.family, Explicit.val]
  have hp : D.p = 0 := by simp [D, Explicit.family, Explicit.val]
  have hE : D.E = 0 := by simp [D, Explicit.family, Explicit.val]
  have hq : D.q = 0 := by simp [D, Explicit.family, Explicit.val]
  have hl : D.ℓ = 0 := by simp [D, Explicit.family, Explicit.val]
  have hz : ProjectionMoments.const (0 : (Explicit.A (R⟦X⟧))⟦X⟧) = 0 := by
    simp [ProjectionMoments.const]
  change graded D = _
  simp only [graded, value, delta, pairTerm, F, H, hB, hp, hE, hq, hl, hz,
    zero_mul, mul_zero, add_zero, map_zero, sub_self]
  simp only [D, axis_l]

variable [Algebra ℚ R]

theorem cleared_prod (p E q : R) :
    Pole.Poly (eta 1 (prodLog p E q) * axisFactor R 2 * axisFactor R 1 * axisFactor R 0) := by
  have h := eta_poly (prodDet p E q) (graded_constant _) (graded_poly _)
  rw [zero_det, graded_empty] at h
  have hh : logOf (prodDet p E q) = prodLog p E q := rfl
  rw [hh] at h
  convert h using 1
  ring

end Turns.Reversal.Straight.First.Face.Linear
