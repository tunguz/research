import Turns.ReversalPolesSpatialMap
import Turns.ReversalPolesSpatialCT
import Turns.ReversalPolesReciprocal

/-!
# Spatial constant term of an arbitrary Laurent phase polynomial

The coefficient polynomial in each phase monomial is evaluated at
the inverse bond square. The localized constant term then gives the
three spatial moments in the original expansion. Transfer to the
signed expansion uses only polynomial identities and injectivity.
-/
noncomputable section
namespace Turns.Reversal.Spatial
open PowerSeries RepeatDegree ProjectionMoments Reciprocal
open scoped Polynomial

variable (K : Type*) [CommRing K]

theorem value_eq (r : K[X]) :
    value K r = r.eval₂ ((f K).comp C) (inv K ^ 2) := by
  have h : (f K).comp C = (inc K).comp C := RingHom.ext (f_C K)
  rw [h,value,Polynomial.coe_eval₂RingHom]

theorem ct_single (e : Exponents) (r : K[X]) :
    ct K (eval K (AddMonoidAlgebra.single e r)) =
      r.eval₂ ((f K).comp C) (inv K ^ 2) * t (f K) (inv K ^ 2) e.1 *
       t (f K) (inv K ^ 2) e.2.1 * t (f K) (inv K ^ 2) e.2.2 := by
  rw [eval_single,ct_scalar,value_eq,axisPower,axisPower,axisPower]
  rw [mul_mul_mul_comm (extRing K _), mul_mul_mul_comm (_ * _), ← map_mul (extRing K),
    ← map_mul (extRing K), ← map_mul (inc3 K), ← map_mul (inc3 K),
    ct_scalar, ct_algebraMap, ct_phases]
  change _ * (_ * f K (_ * _ * _)) = _
  simp only [map_mul,speed,t,f_X]
  ring

theorem ct_eval (W : Phases K[X]) :
    ct K (eval K W) =
      W.coeff.sum (fun e r => r.eval₂ ((f K).comp C) (inv K ^ 2) *
        t (f K) (inv K ^ 2) e.1 * t (f K) (inv K ^ 2) e.2.1 *
        t (f K) (inv K ^ 2) e.2.2) := by
  conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single W]
  simp only [Finsupp.sum,map_sum,ct_single]

theorem ct_transfer (W : Phases K[X]) (Q : K[X])
    (h : ct K (eval K W) = Q.eval₂ ((f K).comp C) (inv K ^ 2)) :
    W.coeff.sum (fun e r => (r : K⟦X⟧) * s K e.1 * s K e.2.1 * s K e.2.2) = (Q : K⟦X⟧) := by
  rw [ct_eval] at h
  exact transfer (f K) (f_injective K) (f_inv K) W Q h

end Turns.Reversal.Spatial
