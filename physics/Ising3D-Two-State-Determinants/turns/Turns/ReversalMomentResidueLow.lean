import Turns.ReversalMomentResidueFrob
import Mathlib.Tactic.LinearCombination

/-! # The four small coefficients of the inverse square root -/

noncomputable section
namespace Turns.LastPole
open scoped LaurentPolynomial PowerSeries
open PowerSeries
variable {K : Type*} [Field K] (e b γ : K)

theorem Fzero : coeff 0 (F e b γ) = 1 := by
  simp [coeff_zero_eq_constantCoeff, F,D,V]

theorem F_expansion :
    F e b γ = 1 + C (tri (2*e) e + tri (2*e) e + LaurentPolynomial.C (b^2)) * X^2 +
      C (2 * LaurentPolynomial.C b * tri (γ+2*e) (-e)) * X^3 +
      C (tri (2*e) e ^ 2 + tri (γ+2*e) (-e) ^ 2) * X^4 := by
  simp only [F,D,V,map_add,map_mul,map_pow,map_ofNat]
  ring

theorem Fone : coeff 1 (F e b γ) = 0 := by
  rw [F_expansion]
  rw [map_add, map_add, map_add, coeff_one, coeff_C_mul_X_pow, coeff_C_mul_X_pow, coeff_C_mul_X_pow]
  norm_num

theorem Ftwo : coeff 2 (F e b γ) =
    tri (2*e) e + tri (2*e) e + LaurentPolynomial.C (b^2) := by
  rw [F_expansion]
  rw [map_add, map_add, map_add, coeff_one, coeff_C_mul_X_pow, coeff_C_mul_X_pow, coeff_C_mul_X_pow]
  norm_num

def Z : Phase K := AddMonoidAlgebra.single 1 1 + AddMonoidAlgebra.single (-1) 1

theorem Z_mul (P : Phase K) (i : ℤ) :
    (Z * P).coeff i = P.coeff (-1+i) + P.coeff (1+i) := by
  rw [Z, add_mul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
    AddMonoidAlgebra.coeff_single_mul_apply, AddMonoidAlgebra.coeff_single_mul_apply]
  simp

theorem Z_side (P : Phase K) : side P = (Z * P).coeff 0 := by simp [Z_mul, side]

variable [CharP K 3]

theorem Ftwo_side : side (coeff 2 (F e b γ)) = e := by
  have h : (3 : K) = 0 := by simpa using CharP.cast_eq_zero K 3
  rw [Ftwo, side]
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, tri_coeff, LaurentPolynomial.C_apply]
  norm_num
  linear_combination e * h

omit [CharP K 3] in
theorem Ftwo_width (j : ℤ) (hj : 1 < j.natAbs) : (coeff 2 (F e b γ)).coeff j = 0 := by
  rw [Ftwo]
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, tri_coeff, LaurentPolynomial.C_apply]
  split_ifs <;> first | omega | ring

variable (G : (Phase K)⟦X⟧)

theorem lowCoeffs (hG : F e b γ * G^2 = 1) (h₀ : constantCoeff G = 1) :
    ct G 0 = 1 ∧ ct G 1 = 0 ∧ side (coeff 0 G) = 0 ∧
    side (coeff 2 G) = e ∧ ct G 9 = (ct G 3)^3 + ct G 3 * (ct G 2)^3 ∧
    side (coeff 8 G) = e * (ct G 2)^3 := by
  have g₀ : coeff 0 G = 1 := by rwa [coeff_zero_eq_constantCoeff]
  have hg : G = F e b γ * G^(3^1) := by
    rw [pow_one, pow_succ G 2, ← mul_assoc, hG, one_mul]
  have gt₀ : coeff 0 (G ^ 3^1) = 1 := by rw [coeff_zero_eq_constantCoeff, map_pow, h₀, one_pow]
  have g₁ : coeff 1 G = 0 := by
    rw [hg, zprod _ _ _ _ {1} (by simp) (by simp; omega), Finset.sum_singleton, Fone, zero_mul]
  have g₂ : coeff 2 G = coeff 2 (F e b γ) := by
    rw [hg, zprod _ _ _ _ {2} (by simp) (by simp; omega), Finset.sum_singleton,
      Nat.sub_self, gt₀, mul_one]
  have g₃ : coeff 3 G = coeff 3 (F e b γ) := by
    rw [hg, zprod _ _ _ _ {0,3} (by simp) (by simp; omega), Finset.sum_pair (by decide),
      Nat.sub_zero, Nat.sub_self, gt₀, show coeff 3 (G ^ 3^1) = (coeff 1 G)^3^1 from zpow G 1 1,
      g₁, zero_pow (by decide), mul_zero, zero_add, mul_one]
  have g₈ : coeff 8 G = coeff 2 (F e b γ) * (coeff 2 G)^3^1 := by
    have hs (j : ℕ) (hj : j ≤ 8) (hh : j ∉ ({2} : Finset ℕ)) :
        coeff j (F e b γ) = 0 ∨ ¬ 3^1 ∣ 8-j := by
      by_cases h : 4 < j
      · exact .inl ((shape_F e b γ).height j h)
      simp only [Finset.mem_singleton] at hh
      right; norm_num; omega
    conv_lhs => rw [hg]
    rw [zprod _ _ _ _ _ (by simp) hs, Finset.sum_singleton,
      show 8-2 = 3^1 * 2 by decide, zpow]
  have g₉ : coeff 9 G = (coeff 3 G)^3^1 + coeff 3 G * (coeff 2 G)^3^1 := by
    have hs (j : ℕ) (hj : j ≤ 9) (hh : j ∉ ({0,3} : Finset ℕ)) :
        coeff j (F e b γ) = 0 ∨ ¬ 3^1 ∣ 9-j := by
      by_cases h : 4 < j
      · exact .inl ((shape_F e b γ).height j h)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hh
      right; norm_num; omega
    conv_lhs => rw [hg]
    rw [zprod _ _ _ _ _ (by simp) hs, Finset.sum_pair (by decide), Fzero, one_mul,
      show 9-0 = 3^1 * 3 by decide, zpow, show 9-3 = 3^1 * 2 by decide, zpow, g₃]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ct, g₀, ← map_one (LaurentPolynomial.C (R := K)), LaurentPolynomial.C_apply]; simp
  · simp [ct,g₁]
  · rw [g₀, ← map_one (LaurentPolynomial.C (R := K)), side, LaurentPolynomial.C_apply, LaurentPolynomial.C_apply]; norm_num
  · rw [g₂,Ftwo_side]
  · unfold ct
    rw [g₉, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      product_ct_small _ _ 1 (by
        intro j hj
        rw [g₃]
        exact (shape_F e b γ).width 3 j (by norm_num at hj; omega)),
      show ((coeff 3 G)^3^1).coeff 0 = (coeff 3 G).coeff 0 ^ 3^1 by
        simpa only [mul_zero] using phase_pow (coeff 3 G) 1 0, pow_one]
  · rw [Z_side, g₈, ← mul_assoc,
      product_ct_small _ _ 1 (by
        intro j hj
        norm_num at hj
        rw [Z_mul, Ftwo_width e b γ _ (by omega), Ftwo_width e b γ _ (by omega), zero_add]),
      ← Z_side, Ftwo_side, pow_one, ct]

end Turns.LastPole
