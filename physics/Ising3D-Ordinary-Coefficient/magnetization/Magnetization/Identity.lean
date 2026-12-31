import Magnetization.RealModel
import Magnetization.RealRow

/-! # The high-field series and the identities of Sections 2 and 3 -/
open Polynomial IsingGalois
namespace Magnetization

/-- The series of Section 1 with n indexed from one. -/
theorem high_field_expansion {y h : ℝ} (hy : y ∈ Set.Ioc (0:ℝ) 1) (hh : 0 < h) :
    Summable (fun n : ℕ => Bval (n+1) y * ((1-y) / (4 * Real.cosh h ^ 2)) ^ (n+1)) ∧
      magnetization y h / Real.tanh h =
        1 + 2 * ∑' n : ℕ, Bval (n+1) y * ((1-y) / (4 * Real.cosh h ^ 2)) ^ (n+1) := by
  obtain ⟨hs, hd⟩ := magnetization_formula y hy.1 hy.2 h hh.ne'
  have ht : 0 < Real.tanh h := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.mpr hh) (Real.cosh_pos h)
  refine ⟨hs, ?_⟩
  rw [magnetization, hd.deriv, mul_div_cancel_left₀ _ ht.ne']
  rfl

theorem polynomial_identity {n : ℕ} (hn : 0 < n) :
    (∃ P : ℤ[X], Bpoly n = P.map (Int.castRingHom ℚ) ∧ P.natDegree ≤ 2*n) ∧
    Bval n 0 = central n ∧
    row n = 1 + ∑ j ∈ Finset.Icc 1 n,
      (((2*n).choose (n+j) : ℝ) / (2*n).choose n) • amplitude j := by
  obtain ⟨P, _, hp, hdeg⟩ := divisibility_and_degree n hn
  refine ⟨⟨P, hp, hdeg⟩, ?_, activity_expansion n (exact_division n hn)⟩
  have he := row_zero hn
  rw [eval_row, sub_zero, one_pow, one_mul, div_eq_one_iff_eq (central_pos n).ne'] at he
  exact he

/-- The conditional averages `pair_average` are the actual Bernstein
coefficients of the normalized row. -/
theorem bernstein_row {n : ℕ} (hn : 0 < n) (p : ℝ) :
    (row n).eval ((1-p)^2) = ∑ j ∈ Finset.range (6*n+1),
      ((6*n).choose j : ℝ) * p^j * (1-p)^(6*n-j) * Pairs.wang n j (ordinary n) := by
  obtain ⟨P, _, hp, hdeg⟩ := divisibility_and_degree n hn
  have hd : (Bpoly n).natDegree < 2*n+1 := by
    rw [hp]
    exact natDegree_map_le.trans_lt (Nat.lt_succ_of_le hdeg)
  rw [← Pairs.bernstein, eval_row, Bval, aeval_eq_sum_range' hd, central, div_mul_eq_mul_div]
  simp only [Algebra.smul_def, eq_ratCast, ordinary]

end Magnetization
