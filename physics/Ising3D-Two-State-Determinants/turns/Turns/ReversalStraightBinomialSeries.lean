import Turns.ReversalStraightActual
import Turns.CircuitEuler

/-!
# Integration of the actual norm at the repeated chart

The pressure-unit power has constant one and the prescribed logarithmic
derivative after the bond rescaling. Equality of the two series follows
in characteristic zero, before imposing integrality or passing to residues.
-/

noncomputable section
namespace Turns.Reversal.Straight

open PowerSeries Poles LaurentNorm Walk
variable {K : Type*} [NormedField K] [IsUltrametricDist K] [CharZero K]
  {Q : ℚ} (x : RepeatScaled Q K) (g : integers K)

theorem actual_binomial_series :
    actualNorm x g = rescale (g : K)
      (PowerSeries.map (Rat.castHom K) (Circuit.unitPower (-Q/2) Circuit.unitTail)) := by
  have h := solves (LogDet.constantCoeff_detSeries
    (symbol (ruleOf (((g:K)/x.s) • x.U) (((g:K)/x.s) • x.V) (((g:K)/x.s) • x.W))))
  change Solves (actualTensor x g) (actualNorm x g) at h
  refine Euler.eq_of_logDerivative h.eq ?_ h.1 ?_
  · have hv : V (actualTensor x g) = rescale (g : K)
        (PowerSeries.map (Rat.castHom K) (mk fun n => (-Q/2) * (Pressure.V n : ℚ))) := by
      ext m
      rw [actual_derivative,coeff_rescale,coeff_map,coeff_mk,Pressure.V,
        show ∀ q : ℚ, Rat.castHom K q = (q : K) from fun _ => rfl]
      push_cast
      ring
    rw [hv, ← map_mul, ← map_mul, Circuit.unitPower_euler]
    ext m
    rw [coeff_rescale, coeff_map, Ising3D.coeff_X_mul_derivative,
      Ising3D.coeff_X_mul_derivative, coeff_rescale, coeff_map, map_mul, map_natCast,
      mul_left_comm]
  · rw [← coeff_zero_eq_constantCoeff_apply,coeff_rescale,coeff_map,
      coeff_zero_eq_constantCoeff_apply,Circuit.unitPower_constant _ Circuit.unitTail_constant,
      map_one,pow_zero,one_mul]

theorem actual_binomial (n : ℕ) :
    coeff n (actualNorm x g) = (g : K)^n *
      ((coeff n (Circuit.unitPower (-Q/2) Circuit.unitTail) : ℚ) : K) := by
  rw [actual_binomial_series,coeff_rescale,coeff_map]
  rfl

end Turns.Reversal.Straight
