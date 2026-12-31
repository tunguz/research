import Magnetization.Model

/-!
# The negative-binomial interpretation of the row

The weights assign mass to all natural-number columns. Their mean
determines the selected column, while their average of all entries
is precisely the evaluated polynomial.
-/

open IsingGalois Polynomial
noncomputable section

namespace Magnetization

def nbWeight (n : ℕ) (y : ℝ) (k : ℕ) : ℝ :=
  (1-y)^n * y^k * multiplicity n k

theorem nbWeight_nonneg {n : ℕ} (hn : 0 < n) {y : ℝ} (hy : y ∈ Set.Ico (0:ℝ) 1)
    (k : ℕ) : 0 ≤ nbWeight n y k :=
  mul_nonneg (mul_nonneg (pow_nonneg (sub_nonneg.mpr hy.2.le) _) (pow_nonneg hy.1 _))
    (multiplicity_pos hn k).le

theorem nbWeight_mass {n : ℕ} (hn : 0 < n) {y : ℝ} (hy : y ∈ Set.Ico (0:ℝ) 1) :
    HasSum (nbWeight n y) 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hy' : ‖y‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg hy.1]; exact hy.2
  have h := (hasSum_choose_mul_geometric_of_norm_lt_one m hy').mul_left ((1-y)^(m+1))
  rw [one_div, mul_inv_cancel₀ (pow_ne_zero _ (sub_pos.mpr hy.2).ne')] at h
  refine h.congr_fun fun k ↦ ?_
  rw [nbWeight, multiplicity, show m.succ + k - 1 = k + m by omega, Nat.choose_symm_add]
  rw [Nat.succ_eq_add_one, mul_assoc, mul_comm (y^k)]

theorem nbWeight_mean (n : ℕ) {y : ℝ} (hy : y ∈ Set.Ico (0:ℝ) 1) :
    HasSum (fun k ↦ nbWeight n y k * k) (n*y/(1-y)) := by
  have h := (nbWeight_mass (Nat.succ_pos n) hy).mul_left (n*y/(1-y))
  rw [mul_one] at h
  rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one, Nat.cast_zero, mul_zero, sub_zero]
  refine h.congr_fun fun k ↦ ?_
  have hrec : ((n+k).choose (k+1) : ℝ) * (k+1) = ((n+k).choose k : ℝ) * n := by
    exact_mod_cast (show (n+k).choose (k+1) * (k+1) = (n+k).choose k * n by
      rw [Nat.choose_succ_right_eq, Nat.add_sub_cancel])
  have hy1 := (sub_pos.mpr hy.2).ne'
  rw [nbWeight, nbWeight, multiplicity, multiplicity,
    show n + (k + 1) - 1 = n + k by omega, show n.succ + k - 1 = n + k by omega,
    Nat.cast_add, Nat.cast_one, mul_assoc, hrec, pow_succ, pow_succ]
  field_simp

theorem column_eq_floor_mean (n : ℕ) {y : ℝ} (hy : y ∈ Set.Ico (0:ℝ) 1) :
    column n y = ⌊∑' k, nbWeight n y k * k⌋₊ := by
  rw [(nbWeight_mean n hy).tsum_eq, column]

/-- The average identity is polynomial in the parameter and holds over
all real values because the entries have finite support. -/
theorem nbWeight_average {n : ℕ} (hn : 0 < n) (y : ℝ) :
    HasSum (fun k ↦ nbWeight n y k * entry n k) ((row n).eval y) := by
  have hz : ∀ k ∉ Finset.range ((Bpoly n).natDegree + 1),
      nbWeight n y k * entry n k = 0 := by
    intro k hk
    have hk' := Nat.lt_of_succ_le (le_of_not_gt (Finset.mem_range.not.mp hk))
    simp [entry, ordinary, coeff_eq_zero_of_natDegree_lt hk']
  convert hasSum_sum_of_ne_finset_zero (L := .unconditional ℕ) hz using 1
  rw [eval_row, Bval, aeval_eq_sum_range, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hm := multiplicity_pos hn k
  have hc := central_pos n
  rw [nbWeight, Algebra.smul_def, eq_ratCast, entry, ordinary]
  field_simp

end Magnetization
