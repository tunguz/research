import Turns.ReversalMixedAxisCutoff

/-!
# An active axis in the perturbation variable

The first factor has no negative phase powers. In the second logarithm
only negative powers occur, one per positive degree of the log expansion.
Both arguments are coefficientwise finite because the ordinary constant
terms are units normalized to one.
-/

noncomputable section
namespace Turns.ReversalMixed.Axis
open PowerSeries Finset
open LaurentPolynomial (T)
open AddMonoidAlgebra (single)

variable {R : Type*} [CommRing R]

private theorem project_sum {ι : Type*} (s : Finset ι) (f : ι → LaurentPolynomial R) :
    project (∑ i ∈ s, f i) = ∑ i ∈ s, project (f i) := by
  let h : LaurentPolynomial R →+ R := ⟨⟨project, by simp [project]⟩, project_add⟩
  exact map_sum h _ _

private theorem positive_power (c d : R⟦X⟧) (n k : ℕ) (a : R⟦X⟧) (j : ℤ)
    (hj : 0 ≤ j) :
    let μ := PowerSeries.map (LaurentPolynomial.C : R →+* LaurentPolynomial R)
    project (coeff n (μ a * C (T j) * (μ c + μ d * C (T 1))^k)) = 0 := by
  let μ := PowerSeries.map (LaurentPolynomial.C : R →+* LaurentPolynomial R)
  let B := μ c + μ d * C (T 1)
  change project (coeff n (μ a * C (T j) * B^k)) = 0
  induction k generalizing a j with
  | zero =>
    rw [pow_zero,mul_one,coeff_mul_C,coeff_map,← LaurentPolynomial.single_eq_C_mul_T,
      project_single,ite_eq_right (not_lt_of_ge hj)]
  | succ k ih =>
    have hd : μ a * C (T j) * B^(k+1) =
        μ (a*c) * C (T j) * B^k + μ (a*d) * C (T (j+1)) * B^k := by
      rw [pow_succ',map_mul,map_mul,LaurentPolynomial.T_add,map_mul]
      dsimp only [B]
      ring
    rw [hd,map_add,project_add,ih _ j hj,ih _ (j+1) (by omega),zero_add]

private theorem map_zero_coeff (a : R⟦X⟧) :
    constantCoeff (PowerSeries.map LaurentPolynomial.C a) =
      LaurentPolynomial.C (constantCoeff a) := by
  rw [← coeff_zero_eq_constantCoeff_apply,coeff_map,coeff_zero_eq_constantCoeff_apply]

variable [Algebra ℚ R]

private theorem positive_factor (c d : R⟦X⟧) (hc : constantCoeff c = 1)
    (hd : constantCoeff d = 0) (n : ℕ) :
    project (coeff n (logOf (PowerSeries.map LaurentPolynomial.C c +
      PowerSeries.map LaurentPolynomial.C d * C (T 1)))) = 0 := by
  let μ := PowerSeries.map (LaurentPolynomial.C : R →+* LaurentPolynomial R)
  have hc' : constantCoeff (μ (1-c) + μ (-d) * C (T 1)) = 0 := by
    simp [μ,map_zero_coeff,hc,hd]
  have h : μ c + μ d * C (T 1) = 1 - (μ (1-c) + μ (-d) * C (T 1)) := by
    rw [map_neg,map_sub,map_one]; ring
  rw [h,Turns.Axis.coeff_log_complement _ hc', project_sum]
  apply sum_eq_zero
  intro k _
  let r := algebraMap ℚ R (-1 / (k:ℚ))
  have hs := positive_power (1-c) (-d) n k (C r) 0 (le_refl _)
  dsimp only at hs
  rw [PowerSeries.map_C,LaurentPolynomial.T_zero,map_one,mul_one,coeff_C_mul] at hs
  rw [← RingHom.map_rat_algebraMap LaurentPolynomial.C]
  exact hs

private theorem negative_factor (g : R⟦X⟧) (hg : constantCoeff g = 0) (n : ℕ) :
    project (coeff n (logOf (1 - PowerSeries.map LaurentPolynomial.C g * C (T (-1))))) =
      coeff n (-logOf (1-g)) := by
  rw [Turns.Axis.coeff_log_complement _ (by simp [map_zero_coeff,hg]),project_sum,map_neg,
    Turns.Axis.coeff_log_complement _ hg,← sum_neg_distrib]
  apply sum_congr rfl
  intro k _
  rw [mul_pow,← map_pow,← map_pow,coeff_mul_C,coeff_map,LaurentPolynomial.T_pow,
    ← RingHom.map_rat_algebraMap LaurentPolynomial.C,← mul_assoc,← map_mul,
    ← LaurentPolynomial.single_eq_C_mul_T,project_single]
  cases k with
  | zero => simp
  | succ k => rw [ite_eq_left (by simp; omega)]

theorem projected_log (c d g : R⟦X⟧) (hc : constantCoeff c = 1)
    (hd : constantCoeff d = 0) (hg : constantCoeff g = 0) (n : ℕ) :
    project (coeff n (logOf ((PowerSeries.map LaurentPolynomial.C c +
      PowerSeries.map LaurentPolynomial.C d * C (T 1)) *
      (1-PowerSeries.map LaurentPolynomial.C g * C (T (-1)))))) =
      coeff n (-logOf (1-g)) := by
  rw [Turns.Axis.logOf_mul _ _ (by simp [map_zero_coeff,hc,hd]) (by simp [map_zero_coeff,hg]), map_add,
    project_add, positive_factor c d hc hd, zero_add, negative_factor g hg]

end Turns.ReversalMixed.Axis
