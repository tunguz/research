import Turns.ReversalMixedAuxSolutionLog
import Turns.ReversalMixedAuxSolutionDiag

/-! # The active logarithm along the regular one-axis solution -/
noncomputable section
namespace Turns.ReversalMixed.Axis
open PowerSeries
open LaurentPolynomial (T)

variable {R : Type*} [CommRing R] [Algebra ℚ R]

theorem curved_axis_log (E B l P Q : R) (G : R⟦X⟧)
    (h : C E * axisD X (C E) (C B) (C l) (C P) (C Q) * G^2 +
      axisC X (C E) (C B) (C l) (C P) (C Q) * G +
      axisA X (C E) (C l) (C P) (C Q) = 0)
    (hG : constantCoeff G = 0) (n : ℕ) :
    project (coeff n (logOf (flat E B l P Q))) = coeff n (-logOf (1-C E*G)) := by
  let d := axisD X (C E) (C B) (C l) (C P) (C Q)
  let c := axisC X (C E) (C B) (C l) (C P) (C Q)
  let a := axisA X (C E) (C l) (C P) (C Q)
  let μ := PowerSeries.map (LaurentPolynomial.C : R →+* LaurentPolynomial R)
  have hvu : C (T 1 : LaurentPolynomial R) * C (T (-1)) = 1 := by
    rw [← map_mul,← LaurentPolynomial.T_add,add_neg_cancel,LaurentPolynomial.T_zero,map_one]
  have t : flat E B l P Q = μ (C E)*μ a*C (T (-1)) + μ c + μ d*C (T 1) := by
    rw [flat,tensor_eq _ _ _ _ _ _ _ _ hvu]
    simp only [μ,flatScalar,RingHom.comp_apply,a,c,d,axisD,axisC,axisA,
      inactiveH,inactiveF,map_add,map_sub,map_mul,map_pow,map_one,map_ofNat,map_C,map_X]
  have hμ : μ (C E)*μ d*(μ G)^2 + μ c*μ G + μ a = 0 := by
    rw [← map_pow,← map_mul,← map_mul,← map_mul,← map_add,← map_add]
    exact (congrArg μ h).trans (map_zero μ)
  have hc : constantCoeff (c + d*(C E*G)) = 1 := by
    simp [c,axisC,inactiveH,inactiveF,hG]
  have hd : constantCoeff d = 0 := by simp [d,axisD]
  have hg : constantCoeff (C E*G) = 0 := by simp [hG]
  rw [t,factor _ _ _ _ _ _ _ hμ hvu,← map_mul μ,← map_mul μ,← map_add μ]
  exact projected_log _ _ _ hc hd hg n

end Turns.ReversalMixed.Axis
