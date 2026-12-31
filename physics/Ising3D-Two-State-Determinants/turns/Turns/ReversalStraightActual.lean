import Turns.ReversalStraightChartRows

/-! # Actual repeated-chart norm at the limiting scale

Rescale the bond variable by g/s directly in all three matrices.
For integral coefficients the lift is canonical. Its logarithmic
derivative follows from the original moment equations.
-/
noncomputable section
namespace Turns.Reversal.Straight

open PowerSeries Poles LaurentNorm Walk
variable {K : Type*} [NormedField K] [CharZero K] [IsUltrametricDist K]
  {Q : ℚ} (x : RepeatScaled Q K) (g : integers K)

def actualTensor : Series K :=
  let t := (g : K) / x.s
  LogDet.detSeries (symbol (ruleOf (t • x.U) (t • x.V) (t • x.W)))

def actualNorm := normSeries (actualTensor x g)

theorem actual_derivative (n : ℕ) :
    coeff n (V (actualTensor x g)) = -(6 * (Q:K) * Pressure.z n * (g:K)^n) := by
  have hr := x.rows.rescale ((g:K) / x.s)
  rw [div_mul_cancel₀ _ x.ne] at hr
  unfold actualTensor
  rw [V_det,coeff_mk]
  split
  · subst n
    rw [show Pressure.z 0 = 0 from Euler.z_table_le_twelve 0 (by decide)]
    simp
  · rw [hr n (by omega)]

def IntegralNorm := ∀ n, ‖coeff n (actualNorm x g)‖ ≤ 1

def integralLift (h : IntegralNorm x g) : (integers K)⟦X⟧ :=
  mk fun n => ⟨_,h n⟩

theorem map_lift (h : IntegralNorm x g) :
    PowerSeries.map (integers K).subtype (integralLift x g h) = actualNorm x g := by
  ext n
  rw [coeff_map,integralLift,coeff_mk]
  rfl

theorem lift_one (h : IntegralNorm x g) : constantCoeff (integralLift x g h) = 1 := by
  apply (integers K).subtype_injective
  rw [← coeff_zero_eq_constantCoeff_apply,← coeff_map,map_lift,coeff_zero_eq_constantCoeff_apply,
    actualNorm,normSeries_constant,map_one]

theorem lift_ghost (h : IntegralNorm x g) (n : ℕ) :
    (integers K).subtype (coeff n (ghostSeries (integralLift x g h))) =
      -(6 * (Q:K) * Pressure.z n * (g:K)^n) := by
  rw [← actual_derivative x g n, ← coeff_map]
  apply congrArg (coeff n)
  have hh := congrArg (PowerSeries.map (integers K).subtype)
    (ghostSeries_eq (lift_one x g h))
  have hm : PowerSeries.map (integers K).subtype (derivative (integralLift x g h)) =
      derivative (actualNorm x g) := by
    rw [← map_lift x g h]
    ext k
    simp [coeff_derivative]
  rw [map_mul,map_lift,map_mul,map_X,hm] at hh
  have hd := (solves (LogDet.constantCoeff_detSeries
    (symbol (ruleOf (((g:K)/x.s) • x.U) (((g:K)/x.s) • x.V) (((g:K)/x.s) • x.W))))).eq
  have hu : IsUnit (actualNorm x g) := isUnit_iff_constantCoeff.mpr
    (by rw [actualNorm,normSeries_constant]; exact isUnit_one)
  exact hu.mul_right_cancel (hh.trans hd.symm)

end Turns.Reversal.Straight

