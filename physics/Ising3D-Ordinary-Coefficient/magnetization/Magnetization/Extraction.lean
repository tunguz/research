import Ising.Shared.Foundations.Prelude

/-!
# Ordinary coefficient extraction

The functional of §4.4 acts on real polynomials by multiplying by the formal
series for `(1 - X)⁻ⁿ` before extracting coefficient `k`.  No convergence or
sign conditions are needed for these identities.
-/

open Polynomial

noncomputable section

namespace Magnetization

/-- The coefficients of the negative-binomial series, indexed by the number
of failures rather than the number of successes. -/
theorem coeff_invOneSubPow {n : ℕ} (hn : 0 < n) (k : ℕ) :
    PowerSeries.coeff k (PowerSeries.invOneSubPow ℝ n).val =
      ((n + k - 1).choose k : ℝ) := by
  rw [PowerSeries.invOneSubPow_val_eq_mk_sub_one_add_choose_of_pos ℝ n hn,
    PowerSeries.coeff_mk, Nat.choose_symm_add, show n - 1 + k = n + k - 1 by omega]

/-- The normalized functional `𝓑_{n,k}` of the paper. -/
def extract (n k : ℕ) : ℝ[X] →ₗ[ℝ] ℝ where
  toFun P := PowerSeries.coeff k ((PowerSeries.invOneSubPow ℝ n).val *
    (P : PowerSeries ℝ)) / ((n + k - 1).choose k : ℝ)
  map_add' P Q := by simp only [coe_add, mul_add, map_add, add_div]
  map_smul' c P := by
    simp only [RingHom.id_apply, coe_smul, mul_smul_comm, map_smul, smul_eq_mul, mul_div_assoc]

theorem extract_apply (n k : ℕ) (P : ℝ[X]) :
    extract n k P = PowerSeries.coeff k ((PowerSeries.invOneSubPow ℝ n).val *
      (P : PowerSeries ℝ)) / ((n + k - 1).choose k : ℝ) := rfl

/-- Normalization fixes every constant. -/
@[simp] theorem extract_C {n : ℕ} (hn : 0 < n) (k : ℕ) (c : ℝ) :
    extract n k (C c) = c := by
  have hd : (0 : ℝ) < ((n + k - 1).choose k : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  rw [extract_apply, coe_C, PowerSeries.coeff_mul_C, coeff_invOneSubPow hn,
    mul_comm, mul_div_cancel_right₀ _ hd.ne']

/-- At column zero extraction agrees with evaluation. -/
@[simp] theorem extract_zero (n : ℕ) (P : ℝ[X]) :
    extract n 0 P = P.eval 0 := by
  have h : PowerSeries.constantCoeff (PowerSeries.invOneSubPow ℝ n).val = 1 := by
    cases n with
    | zero => simp [PowerSeries.invOneSubPow_zero]
    | succ n =>
      rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_invOneSubPow (Nat.succ_pos _)]
      simp
  rw [extract_apply, PowerSeries.coeff_zero_eq_constantCoeff, map_mul, h,
    constantCoeff_coe, Nat.choose_zero_right, Nat.cast_one, div_one, one_mul, coeff_zero_eq_eval_zero]

/-- Extraction cancels the factor introduced by polynomial evaluation. -/
theorem extract_cancel {n : ℕ} (_hn : 0 < n) (k : ℕ) (P : ℝ[X]) :
    extract n k ((1 - X)^n * P) = P.coeff k / ((n + k - 1).choose k : ℝ) := by
  rw [extract_apply, coe_mul, coe_pow, coe_sub, coe_one, coe_X, ← mul_assoc,
    ← PowerSeries.invOneSubPow_inv_eq_one_sub_pow ℝ n, Units.val_inv, one_mul, coeff_coe]

/-- Exact action on the linear monomial. -/
theorem extract_X {n k : ℕ} (hn : 0 < n) (hk : 0 < k) :
    extract n k X = (k : ℝ) / (n + k - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have hd : (0 : ℝ) < ((n + k).choose (k + 1) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hnk : (0 : ℝ) < n + k := by positivity
  have hr := Nat.add_one_mul_choose_eq (n + k - 1) k
  rw [Nat.sub_add_cancel (by omega : 1 ≤ n + k)] at hr
  rw [extract_apply, coe_X, PowerSeries.coeff_succ_mul_X, coeff_invOneSubPow hn,
    show n + k.succ - 1 = n + k by omega, Nat.cast_succ,
    show (n : ℝ) + (k + 1) - 1 = n + k by ring, div_eq_div_iff hd.ne' hnk.ne',
    mul_comm, mul_comm ((k : ℝ) + 1)]
  exact_mod_cast hr

/-- The centered linear term at the saddle has a small but nonzero correction. -/
theorem extract_centered {n k : ℕ} (hn : 0 < n) (hk : 0 < k) :
    extract n k (X - C ((k : ℝ) / (n + k))) = ((k : ℝ) / (n + k)) / (n + k - 1) := by
  have hd : (0 : ℝ) < n + k - 1 := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith [show (0 : ℝ) < n by positivity]
  rw [map_sub, extract_C hn, extract_X hn hk]
  field_simp
  ring

end Magnetization
