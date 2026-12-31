import Magnetization.Model

/-!
# Two exact coefficient extractions for the finite prescription

The first extraction, in activity, uses a central binomial convolution.
The second, in temperature, divides by the formal unit `(1 - Y)^n`.
Both take place over the integers.
-/

open IsingGalois Polynomial
open scoped PowerSeries
noncomputable section

namespace Magnetization

/-- `[z^n] (1 + z)^(2n) A(z,Y)`, still a polynomial in `Y`. -/
def activityCoeff (n : ℕ) (A : (ℤ[X])⟦X⟧) : ℤ[X] :=
  PowerSeries.coeff n ((1 + PowerSeries.X) ^ (2*n) * A)

/-- `[z^n Y^k] (1 + z)^(2n) A(z,Y) / (1 - Y)^n`. -/
def jointCoeff (n k : ℕ) (A : (ℤ[X])⟦X⟧) : ℤ :=
  PowerSeries.coeff k ((PowerSeries.invOneSubPow ℤ n).val *
    (activityCoeff n A : ℤ⟦X⟧))

/-- The contribution of the unmarked constant in the finite prescription. -/
def unmarked (n k : ℕ) : ℤ :=
  ((n.centralBinom / 2 : ℕ) : ℤ) * ((n+k-1).choose k : ℤ)

theorem activityCoeff_eq_sum (n : ℕ) (A : (ℤ[X])⟦X⟧) (h0 : PowerSeries.coeff 0 A = 0) :
    activityCoeff n A = ∑ j ∈ Finset.Icc 1 n,
      ((2*n).choose (n+j) : ℤ[X]) * PowerSeries.coeff j A := by
  have hs : Finset.range n.succ = insert 0 (Finset.Icc 1 n) := by
    ext j
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  have he : ((1 + PowerSeries.X) ^ (2*n) : (ℤ[X])⟦X⟧) =
      (((1 + X) ^ (2*n) : (ℤ[X])[X]) : (ℤ[X])⟦X⟧) := by
    rw [coe_pow, coe_add, coe_one, coe_X]
  rw [activityCoeff, he, mul_comm, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, hs, Finset.sum_insert (by simp)]
  simp only [h0, zero_mul, zero_add, coeff_coe, coeff_one_add_X_pow]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj' := (Finset.mem_Icc.mp hj).2
  rw [Nat.choose_symm_of_eq_add (show 2*n = (n-j) + (n+j) by omega), mul_comm]

/-- Stabilized marked-site coefficients give the numerator `Cpoly` of LLQS. -/
theorem activityCoeff_map (n : ℕ) (A : (ℤ[X])⟦X⟧) (h0 : PowerSeries.coeff 0 A = 0)
    (hA : ∀ j ∈ Finset.Icc 1 n, -(PowerSeries.coeff j A).map (Int.castRingHom ℚ) = G j) :
    (activityCoeff n A).map (Int.castRingHom ℚ) =
      C ((Nat.choose (2*n) n : ℚ) / 2) - Cpoly n := by
  rw [activityCoeff_eq_sum n A h0, Polynomial.map_sum, Cpoly, sub_add_eq_sub_sub,
    sub_self, zero_sub, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Polynomial.map_mul, Polynomial.map_natCast, ← hA j hj, smul_neg, neg_neg,
    smul_eq_C_mul, C_eq_natCast]

/-- The central-binomial convolution equals the marked correction before
the final extraction in temperature. -/
theorem activityCoeff_eq {n : ℕ} (hn : 0 < n) (A : (ℤ[X])⟦X⟧)
    (h0 : PowerSeries.coeff 0 A = 0)
    (hA : ∀ j ∈ Finset.Icc 1 n, -(PowerSeries.coeff j A).map (Int.castRingHom ℚ) = G j)
    (P : ℤ[X]) (hP : Cpoly n = (1 - X) ^ n * P.map (Int.castRingHom ℚ)) :
    activityCoeff n A = C ((n.centralBinom / 2 : ℕ) : ℤ) - (1 - X)^n * P := by
  apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
  rw [activityCoeff_map n A h0 hA, hP, Polynomial.map_sub, Polynomial.map_C,
    _root_.map_natCast, Nat.cast_div_charZero (Nat.two_dvd_centralBinom_of_one_le hn),
    Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_one, map_X,
    Nat.centralBinom, Nat.cast_ofNat]

/-- The final extraction cancels the exact divisibility factor. -/
theorem jointCoeff_eq {n : ℕ} (hn : 0 < n) (k : ℕ) (A : (ℤ[X])⟦X⟧)
    (h0 : PowerSeries.coeff 0 A = 0)
    (hA : ∀ j ∈ Finset.Icc 1 n, -(PowerSeries.coeff j A).map (Int.castRingHom ℚ) = G j)
    (P : ℤ[X]) (hP : Cpoly n = (1 - X) ^ n * P.map (Int.castRingHom ℚ)) :
    unmarked n k - jointCoeff n k A = P.coeff k := by
  rw [jointCoeff, activityCoeff_eq hn A h0 hA P hP, coe_sub, coe_C, coe_mul,
    coe_pow, coe_sub, coe_one, coe_X, mul_sub, ← mul_assoc,
    ← PowerSeries.invOneSubPow_inv_eq_one_sub_pow ℤ n, Units.val_inv, one_mul,
    _root_.map_sub, PowerSeries.coeff_mul_C, coeff_coe,
    PowerSeries.invOneSubPow_val_eq_mk_sub_one_add_choose_of_pos ℤ n hn,
    PowerSeries.coeff_mk, Nat.choose_symm_add, show n - 1 + k = n + k - 1 by omega,
    unmarked, mul_comm, sub_sub_cancel]

end Magnetization
