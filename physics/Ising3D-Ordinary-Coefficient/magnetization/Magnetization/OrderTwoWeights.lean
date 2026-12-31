import Magnetization.NegativeBinomial
import Magnetization.Pairs

/-! # The two weight rows in the order-two example -/

open Polynomial
namespace Magnetization

private theorem conditional_weight_two {k : ℕ} (hk : k ≤ 4) :
    792 * Pairs.probability 2 5 k =
    ((2+k-1).choose k : ℝ) * (4 * ((8-2*k).choose 3 : ℝ) +
      4 * ((8-2*k).choose 2 : ℝ) + ((8-2*k).choose 1 : ℝ)) := by
  have he : ((X*(2+X))^2 : ℝ[X]) = 4*X^2 + 4*X^3 + X^4 := by ring
  rw [Pairs.probability_eq 2 5 k (by decide) hk, he, add_mul, add_mul,
    mul_assoc (4:ℝ[X]), mul_assoc (4:ℝ[X]), coeff_add, coeff_add, coeff_ofNat_mul,
    coeff_ofNat_mul, coeff_X_pow_mul', coeff_X_pow_mul', coeff_X_pow_mul']
  norm_num [coeff_one_add_X_pow, show (6*2).choose 5 = 792 by decide]
  ring

theorem order_two_weights :
    ⌊12 * (1 - Real.sqrt (1/3))⌋₊ = 5 ∧
    (List.range 5).map (fun k => 729 * nbWeight 2 (1/3) k) = [324,216,108,48,20] ∧
    (List.range 5).map (fun k => 792 * Pairs.probability 2 5 k) = [344,292,132,24,0] := by
  have he := Real.sq_sqrt (show (0:ℝ) ≤ 1/3 by norm_num)
  have hp := Real.sqrt_nonneg (1/3)
  refine ⟨Nat.floor_eq_iff (by nlinarith) |>.mpr ⟨by push_cast; nlinarith,
    by push_cast; nlinarith⟩, ?_, ?_⟩
  · norm_num [show List.range 5 = [0,1,2,3,4] by decide, nbWeight, multiplicity, Nat.choose]
  · simp only [show List.range 5 = [0,1,2,3,4] by decide, List.map_cons, List.map_nil]
    rw [conditional_weight_two (by decide), conditional_weight_two (by decide),
      conditional_weight_two (by decide), conditional_weight_two (by decide),
      conditional_weight_two (by decide)]
    norm_num [Nat.choose]

end Magnetization
