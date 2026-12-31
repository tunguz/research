import Turns.ReversalPolesUniversal

/-!
# Coefficient extraction in the two-marker polynomial

A monomial `a^j t^d` contributes at parameter degree `d + j`, with
unchanged explicit degree `j` and zero implicit moment degree.
-/
noncomputable section
namespace Turns.ReversalMixed.Universal
open PowerSeries Turns.Reversal.ProjectionMoments.Pole.Explicit

variable {K : Type*} [CommRing K]

private theorem grade_monomial (d j : ℕ) (x : K) :
    grade K (Polynomial.monomial d (Polynomial.monomial j x)) =
      C (C (C x * X ^ j)) * X ^ (d+j) := by
  rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.C_mul_X_pow_eq_monomial,
    map_mul Polynomial.C, map_pow Polynomial.C]
  change grade K (k K x * a K ^ j * t K ^ d) = _
  rw [map_mul, map_mul, map_pow, map_pow, grade_k, grade_a, grade_t, val,
    map_mul C, map_mul C, map_pow C, map_pow C]
  ring

theorem grade_full (f : Base K) (ν : ℕ) :
    coeff ν (grade K f) = C (mk fun j => if j ≤ ν then (f.coeff (ν-j)).coeff j else 0) := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg =>
    rw [map_add, map_add, hf, hg, ← map_add]
    congr 1
    ext1 j
    simp only [map_add, coeff_mk, Polynomial.coeff_add]
    split <;> simp
  | monomial d b =>
    induction b using Polynomial.induction_on' with
    | add f g hf hg =>
      rw [map_add, map_add, map_add, hf, hg, ← map_add]
      congr 1
      ext1 j
      simp only [map_add, coeff_mk, Polynomial.coeff_add]
      split <;> simp
    | monomial j x =>
      rw [grade_monomial, coeff_C_mul, coeff_X_pow]
      split
      · rename_i he
        rw [mul_one]
        congr 1
        ext1 i
        rw [coeff_C_mul, coeff_X_pow, coeff_mk]
        by_cases hi : i = j
        · subst i
          rw [ite_eq_left rfl, mul_one, ite_eq_left (by omega),
            show ν-j = d by omega, Polynomial.coeff_monomial_same, Polynomial.coeff_monomial_same]
        · rw [ite_eq_right hi, mul_zero]
          split
          · rw [Polynomial.coeff_monomial_of_ne _ (show ν-i ≠ d by omega), Polynomial.coeff_zero]
          rfl
      · rename_i he
        rw [mul_zero, ← map_zero C]
        congr 1
        ext1 i
        rw [map_zero, coeff_mk]
        split
        · by_cases hd : ν-i = d
          · rw [hd, Polynomial.coeff_monomial_same,
              Polynomial.coeff_monomial_of_ne _ (show i ≠ j by omega)]
          rw [Polynomial.coeff_monomial_of_ne _ hd, Polynomial.coeff_zero]
        rfl

end Turns.ReversalMixed.Universal
