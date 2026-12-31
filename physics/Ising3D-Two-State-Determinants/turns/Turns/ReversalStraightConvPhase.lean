import Turns.ReversalProjectionRows
import Turns.ReversalProjectionMomentsEta
import Turns.ReversalStraightFirstFaceLinear

/-!
# The first amplitude coefficient of the straight logarithm

Only the three variables p, E, q carry the amplitude marker η. The
phase filtration bounds the negative phase weight by its η degree,
independently of the thermal order and both radial exponents.
-/
noncomputable section
namespace Turns.Reversal.Straight.First.Face.Linear
open PowerSeries ProjectionMoments ProjectionMoments.Pole

variable {R : Type*} [CommRing R] [Algebra ℚ R]

def prodLog (p E q : R) : Double (Explicit.A (R⟦X⟧⟦X⟧)) :=
  logOf (graded (Explicit.family 1 0 (C X) 0 (X * C (C p)) (X * C (C E)) (X * C (C q))))

theorem bound_phase (p E q : R) (y t s a r : ℕ) (e : Exponents) (h : 1 < cost e) :
    coeff r (coeff 1 (coeff a (coeff s ((coeff t (coeff y (prodLog p E q))).coeff e)))) = 0 := by
  let u := Filtration.variableOrder R⟦X⟧
  have hx (x : R) : X * C (C x) ∈ u.F 1 :=
    Ideal.mem_span_singleton.mpr (by rw [pow_one]; exact dvd_mul_right _ _)
  have hη : ((coeff t (coeff y (prodLog p E q))).coeff e) ∈ u.ps.ps.F (cost e) :=
    u.ps.ps.log_mem (Explicit.family 1 0 (C X) 0 (X * C (C p)) (X * C (C E)) (X * C (C q)))
      (u.ps.ps.C_mem (u.ps.C_mem (u.C_mem (hx p))))
      (u.ps.ps.C_mem (u.ps.C_mem (u.C_mem (hx E))))
      (u.ps.ps.C_mem (u.ps.C_mem (u.C_mem (hx q)))) y t e
  have ha := u.coeff_mem (u.ps.coeff_mem hη s) a
  rw [X_pow_dvd_iff.mp (Ideal.mem_span_singleton.mp ha) 1 h, map_zero]

end Turns.Reversal.Straight.First.Face.Linear
