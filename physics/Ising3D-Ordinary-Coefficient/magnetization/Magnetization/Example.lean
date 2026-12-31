import Magnetization.Bridge
import Ising.PaperII.Arithmetic.LowOrders.Moment

/-! # The three answers at order two in Section 2 -/
open IsingGalois Polynomial
namespace Magnetization

private theorem wang_two (a : ℕ → ℝ)
    (h0 : a 0 = 3) (h1 : a 1 = 6) (h2 : a 2 = 9) (h3 : a 3 = 8) (h4 : a 4 = 7) :
    Pairs.wang 2 5 a = 98/99 := by
  have he : ((X*(2+X))^2 * ∑ k ∈ Finset.range (2*2+1),
      C (a k) * (1+X)^(4*2-2*k) : ℝ[X]) =
       132 * X^2 + 580 * X^3 + 1425 * X^4 + 2352 * X^5 + 2768 * X^6 +
       2376 * X^7 + 1485 * X^8 + 660 * X^9 + 198 * X^10 + 36 * X^11 + 3 * X^12 := by
    norm_num [map_ofNat, Finset.sum_range_succ, h0,h1,h2,h3,h4]
    ring
  rw [Pairs.wang, he]
  norm_num [coeff_ofNat_mul,coeff_X_pow,Nat.choose]

theorem order_two :
    (row 2).eval (1/3) = 2068/2187 ∧ Pairs.wang 2 5 (ordinary 2) = 98/99 ∧
      entry 2 (column 2 (1/3)) = 1 := by
  have hp : Bpoly 2 = 3 + 6*X + 9*X^2 + 8*X^3 + 7*X^4 := by
    rw [ch_Bpoly_eq 2 (by decide), Ising3D.p2V_B_values.2.1]
    simp
  refine ⟨?_, wang_two _ ?_ ?_ ?_ ?_ ?_, ?_⟩
  all_goals norm_num [map_ofNat, eval_row, Bval, hp, ordinary, multiplicity, entry, column, central,
    coeff_ofNat_mul, coeff_X_pow, coeff_X, Nat.choose]

end Magnetization
