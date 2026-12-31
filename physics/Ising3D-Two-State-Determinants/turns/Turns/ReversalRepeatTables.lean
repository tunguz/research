import Turns.ReversalRepeatNorm
import Turns.ReversalPolesTensor
import Turns.ReversalRepeatDegreeVariation
import Turns.ReversalRepeatDegreeNorm

/-! # Both tables at the midpoint chart from the actual determinant -/

noncomputable section
namespace Turns.Reversal.Poles

open PowerSeries Walk Repeated RepeatDegree

variable {K : Type*} [NormedField K] [CharZero K]

namespace RepeatWalk

set_option maxHeartbeats 600000 in
theorem tensorNorm : TensorNorm (N K) := by
  intro n m x
  rw [eval_weighted,N,normIntegral,← coeff_map,map_normPoint]
  have hdef : specialize x ∘ MvPolynomial.X = fun i => C (x i) * X ^ Repeated.weight i := by
    funext i
    simp [specialize]
  rw [hdef,show specialize x (MvPolynomial.C (2:K)⁻¹) = C (2:K)⁻¹ by simp [specialize],
    normPoint,projected_norm (ReversalTensor.constant_series _),nest_bond]
  exact bond_norm _ _ _ _ _ _ _ (mul_inv_cancel₀ (by norm_num : (2:K) ≠ 0)) m (2*n)

variable {Q : ℚ} {s : K} {A B D : Mat K}

theorem eval_N (h : RepeatInput Q s A B D) (hd : (A-D).det = 1) (n : ℕ) :
    coeff n (halve (LaurentNorm.normSeries (LogDet.detSeries (symbol (ruleOf A B D))))) =
      MvPolynomial.eval (repeatTuple A B D) (N K n) := by
  have he := input_eq h
  rw [hd,sub_self] at he
  rw [coeff_halve,N,normIntegral,← coeff_map,map_normPoint,MvPolynomial.eval_C,normPoint,
    show MvPolynomial.eval (repeatTuple A B D) ∘ MvPolynomial.X = repeatTuple A B D by
      funext i; simp, he]
  change coeff (2*n) (LaurentNorm.normSeries
    (LogDet.detSeries (symbol (rule A D fun _ _ => B)))) = _
  rw [ReversalTensor.detSeries]

omit [CharZero K] in
private theorem odd_zero (h : RepeatInput Q s A B D) (k : ℕ) :
    coeff (2*k+1) (LaurentNorm.V (LogDet.detSeries (symbol (ruleOf A B D)))) = 0 := by
  have hz : Pressure.z (2*k+1) = 0 := by
    apply Int.cast_injective (α := ℚ)
    rw [Pressure.z_cast,Pressure.coeff_odd]
    ring
  rw [LaurentNorm.V_det, coeff_mk,ite_eq_right (by omega),h.rows _ (by omega),hz]
  simp

private theorem halve_coeff [IsUltrametricDist K] (h : RepeatInput Q s A B D) (hd : (A-D).det = 1)
    (n : ℕ) (hn : 2 ≤ n) :
    coeff n (C 2⁻¹ * halve (LaurentNorm.V (LogDet.detSeries (symbol (ruleOf A B D))))) =
      -3 * MvPolynomial.eval (repeatTuple A B D) ((W K n).coeff 0) := by
  have hw := eval_rows h n hn
  rw [hd,sub_self,decompose,mul_zero,zero_add] at hw
  rw [coeff_C_mul,coeff_halve,LaurentNorm.V_det, coeff_mk,ite_eq_right (by omega),
    h.rows _ (by omega),hw]
  ring

end RepeatWalk

open RepeatWalk

variable [IsUltrametricDist K] {Q : ℚ} {s : K} {A B D : Mat K}

theorem RepeatInput.tables (h : RepeatInput Q s A B D) (h₃ : ‖(3:K)‖ < 1) :
    RepeatTables Q s A B D := by
  refine ⟨W K,integralRows h₃,tensorWalk,firstVariation K,eval_rows h,?_⟩
  intro hd
  let P := LogDet.detSeries (symbol (ruleOf A B D))
  refine ⟨N K,halve (LaurentNorm.normSeries P),C 2⁻¹ * halve (LaurentNorm.V P),
    tensorNorm,N_integral h₃,?_,eval_N h hd,?_,halve_coeff h hd⟩
  · rw [← coeff_zero_eq_constantCoeff_apply,coeff_halve,mul_zero,
      coeff_zero_eq_constantCoeff_apply,LaurentNorm.normSeries_constant]
  · exact halve_derivative (odd_zero h)
      (LaurentNorm.solves (LogDet.constantCoeff_detSeries _)).eq

theorem RepeatInput.second_scale [IsAlgClosed K] (h : RepeatInput Q s A B D)
    (h₃ : ‖(3:K)‖ < 1) (hq : Q ≠ 0) (hf : RepeatFinite K) :
    Nonempty (RepeatScaled Q K) :=
  h.scaled h₃ hq (h.tables h₃) hf

end Turns.Reversal.Poles
