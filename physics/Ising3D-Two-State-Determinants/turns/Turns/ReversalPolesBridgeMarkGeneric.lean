import Turns.ReversalPolesFlux
import Turns.ReversalStraightMarkRows

/-!
# Number of powers and normalization of the marked logarithm

The marked order N includes the constant summand, whose coefficient
is zero. Thus the corresponding positive powers end at N−1.
-/
noncomputable section
namespace Turns.Reversal.Straight.Flux
open Mark.Projection Finset

variable {K A : Type*} [Field K] [CharZero K] [CommRing A] [Algebra ℚ A]
    (ψ : Mark.Rep (Coeff K) →+* Graded A)

theorem marked_rat (j : ℕ) :
    ψ (Mark.C (logWeight K j)) =
      algebraMap ℚ (Graded A) ((-1:ℚ)^(j+1) / (3*(j:ℚ))) := by
  let f : K →+* Graded A := ψ.comp (AddMonoidAlgebra.singleZeroRingHom.comp
    (AddMonoidAlgebra.singleZeroRingHom.comp LaurentPolynomial.C))
  have h := RingHom.map_rat_algebraMap f ((-1:ℚ)^(j+1) / (3*(j:ℚ)))
  rw [map_div₀,map_pow,map_neg,map_one,map_mul,map_ofNat,map_natCast] at h
  exact h

private theorem neg_factor (f : Graded A) (j : ℕ) :
    3 * (algebraMap ℚ (Graded A) ((-1:ℚ)^(j+1) / (3*(j:ℚ))) * (f-1)^j) =
    algebraMap ℚ (Graded A) (-1/(j:ℚ)) * (1-f)^j := by
  have h : ((3:ℚ)*((-1:ℚ)^(j+1) / (3*(j:ℚ)))) * (-1)^j = -1/(j:ℚ) := by
    rw [← mul_div_assoc, div_mul_eq_mul_div, pow_succ]
    have he : ((-1:ℚ)^j)*(-1)^j = 1 := by rw [← mul_pow,neg_one_mul,neg_neg,one_pow]
    have hn : 3 * ((-1:ℚ)^j * -1) * (-1)^j = 3 * -1 := by
      linear_combination -3 * he
    rw [hn,mul_div_mul_left _ _ (show (3:ℚ) ≠ 0 by norm_num)]
  have hf : f-1 = algebraMap ℚ (Graded A) (-1)*(1-f) := by simp
  rw [hf,mul_pow,← map_pow,← mul_assoc,← mul_assoc]
  rw [← map_ofNat (algebraMap ℚ (Graded A)) 3,← map_mul,← map_mul,h]

theorem marked_sum (N : ℕ) (f : Mark.Rep (Coeff K)) :
    3 * ψ (Mark.logSum N (logWeight K) f) = logN (N-1) (ψ f) := by
  simp only [Mark.logSum,map_sum,map_mul,marked_rat,map_pow,map_sub,map_one,
    mul_sum,neg_factor]
  cases N with
  | zero => simp [logN]
  | succ n =>
    rw [sum_range_succ']
    simp only [Nat.cast_add,Nat.cast_one,Nat.cast_zero,div_zero,map_zero,
      zero_mul,add_zero,logN,Nat.add_sub_cancel]

end Turns.Reversal.Straight.Flux
