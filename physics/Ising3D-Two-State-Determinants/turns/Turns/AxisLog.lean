import Mathlib.RingTheory.PowerSeries.Log
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Turns.Axis

/-!
# The logarithm of the scalar axis factor

An exact finite coefficient expansion in the four multiplicities of the three
pair terms and the triangle. The coefficients come from Mathlib's formal logarithm
and the multinomial theorem.
-/

noncomputable section

namespace Turns.Axis

open PowerSeries Finset

variable {S : Type*} [CommRing S] [Algebra ℚ S]

/-- The order-`n` coefficient of `log(1 - f)` only uses powers through `n`. -/
theorem coeff_log_complement (f : S⟦X⟧) (hf : constantCoeff f = 0) (n : ℕ) :
    coeff n (logOf (1 - f)) =
      ∑ m ∈ range (n+1), algebraMap ℚ S (-1 / (m : ℚ)) * coeff n (f^m) := by
  rw [logOf_eq, sub_right_comm, sub_self, zero_sub,
    coeff_subst' (HasSubst.of_constantCoeff_zero' (by simp [hf] : constantCoeff (-f) = 0)),
    finsum_eq_sum_of_support_subset _ (s := range (n+1))]
  · apply sum_congr rfl
    intro m _
    by_cases hm : m = 0
    · simp [hm]
    have h : (-1 : ℚ)^(m+1) / m * (-1)^m = -1 / m := by
      rw [div_mul_eq_mul_div, pow_succ, mul_right_comm, ← mul_pow]
      simp
    rw [coeff_log, ite_eq_right hm, smul_eq_mul,
      show -f = C (algebraMap ℚ S (-1)) * f by simp, mul_pow, ← map_pow, coeff_C_mul,
      ← mul_assoc, ← map_pow, ← map_mul, h]
  · intro m hm
    simp only [Finset.mem_coe, mem_range]
    by_contra! h
    obtain ⟨g, hg⟩ := X_dvd_iff.mpr (show constantCoeff (-f) = 0 by simp [hf])
    apply hm
    dsimp only
    rw [hg, mul_pow, coeff_X_pow_mul', ite_eq_right (by omega), smul_zero]

/-- The exact numerical coefficient of an ordered tuple of four multiplicities. -/
def logWeight (u v w h : ℕ) : ℚ :=
  if u+v+w+h = 0 then 0 else
    -((u+v+w+h-1).factorial : ℚ) /
      ((u.factorial : ℚ) * v.factorial * w.factorial * h.factorial)

theorem logWeight_eq (k : Fin 4 → ℕ) (m : ℕ) (hm : ∑ i, k i = m) :
    (-1 : ℚ) / m * Nat.multinomial univ k = logWeight (k 0) (k 1) (k 2) (k 3) := by
  have hk := Nat.multinomial_spec univ k
  rw [hm, Fin.prod_univ_four] at hk
  rw [Fin.sum_univ_four] at hm
  rw [logWeight, hm]
  cases m with
  | zero => simp
  | succ m =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    rw [Nat.factorial_succ] at hk
    have h : ((k 0).factorial : ℚ) * (k 1).factorial * (k 2).factorial *
        (k 3).factorial * Nat.multinomial univ k = (m.succ : ℚ) * m.factorial := by
      exact_mod_cast hk
    have hp (i : ℕ) : (i.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero i
    field_simp [hp]
    linear_combination -h

/-- The letters are ordered as 23, 31, 12, then the triangle. -/
private def letters (P Q R d : S) (x y z : S⟦X⟧) : Fin 4 → S⟦X⟧ :=
  ![C P * y * z, C Q * z * x, C R * x * y, C d * x * y * z]

omit [Algebra ℚ S] in
private theorem letters_product (P Q R d : S) (x y z : S⟦X⟧) (k : Fin 4 → ℕ) :
    ∏ i, letters P Q R d x y z i ^ k i =
      C (P ^ k 0 * Q ^ k 1 * R ^ k 2 * d ^ k 3) *
      (x ^ (k 1 + k 2 + k 3) * y ^ (k 2 + k 0 + k 3) * z ^ (k 0 + k 1 + k 3)) := by
  rw [Fin.prod_univ_four]
  simp [letters, mul_pow, pow_add]
  ring

/-- Coefficient formula for the inside of the square in `det_adjugate_turns`.
The pair letters are `P = p₂₃`, `Q = p₃₁` and `R = p₁₂`. -/
theorem coeff_log_factor (P Q R d : S) (x y z : S⟦X⟧)
    (hx : constantCoeff x = 0) (hy : constantCoeff y = 0) (hz : constantCoeff z = 0) (n : ℕ) :
    coeff n (logOf (factor x y z (C R) (C P) (C Q) (C d))) =
      ∑ m ∈ range (n+1), ∑ k ∈ piAntidiag (univ : Finset (Fin 4)) m,
        algebraMap ℚ S (logWeight (k 0) (k 1) (k 2) (k 3)) *
        (P ^ k 0 * Q ^ k 1 * R ^ k 2 * d ^ k 3) *
        coeff n (x ^ (k 1 + k 2 + k 3) * y ^ (k 2 + k 0 + k 3) * z ^ (k 0 + k 1 + k 3)) := by
  have hf : factor x y z (C R) (C P) (C Q) (C d) = 1 - ∑ i, letters P Q R d x y z i := by
    simp [factor, Fin.sum_univ_four, letters]
    ring
  have h0 : constantCoeff (∑ i, letters P Q R d x y z i) = 0 := by
    simp [Fin.sum_univ_four, letters, hx, hy, hz]
  rw [hf, coeff_log_complement _ h0]
  apply sum_congr rfl
  intro m _
  rw [sum_pow_eq_sum_piAntidiag, map_sum, Finset.mul_sum]
  apply sum_congr rfl
  intro k hk
  rw [letters_product, ← logWeight_eq k m (mem_piAntidiag.mp hk).1,
    ← map_natCast (C : S →+* S⟦X⟧), coeff_C_mul, coeff_C_mul,
    map_mul (algebraMap ℚ S), map_natCast]
  simp only [mul_assoc]

/-- Logarithmic differentiation for formal power series with constant term one. -/
theorem derivative_logOf_mul_self (f : S⟦X⟧) (hf : constantCoeff f = 1) :
    derivative (logOf f) * f = derivative f := by
  have h : HasSubst (f - 1) := .of_constantCoeff_zero' (by simp [hf])
  have e := congrArg (subst (f - 1)) (derivative_log_mul_one_add_X (A := S))
  rw [subst_mul h, subst_add h, subst_X h,
    show subst (f - 1) (1 : S⟦X⟧) = 1 by rw [← coe_substAlgHom h, map_one],
    add_sub_cancel] at e
  rw [logOf_eq, derivative_subst h, map_sub, derivative_one, sub_zero,
    mul_right_comm, e, one_mul]

/-- The logarithm is additive on products with constant term one. -/
theorem logOf_mul (f g : S⟦X⟧) (hf : constantCoeff f = 1) (hg : constantCoeff g = 1) :
    logOf (f*g) = logOf f + logOf g := by
  let : HasUniqueDiv S := .of_module_rat S
  have h : constantCoeff (f*g) = 1 := by simp [hf, hg]
  have hu : IsUnit (f*g) := isUnit_iff_constantCoeff.mpr (by rw [h]; exact isUnit_one)
  apply derivative.ext
  · apply hu.mul_right_cancel
    rw [derivative_logOf_mul_self _ h, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      map_add, add_mul, ← mul_assoc, derivative_logOf_mul_self _ hf,
      mul_comm f g, ← mul_assoc, derivative_logOf_mul_self _ hg]
    ring
  · rw [constantCoeff_logOf h, map_add, constantCoeff_logOf hf, constantCoeff_logOf hg, add_zero]

end Turns.Axis
