import Turns.ReversalProjectionEval

/-!
# Evaluation commutes with a proper formal logarithm

The outer and inner orders both bound each contributing power of the
logarithm. Taking the inner bound first permits ordinary finite sums of
Cauchy products. In particular no infinite rearrangement of logarithm
powers, or division by an integer in a residue field, is used.
-/

noncomputable section
namespace Turns.Projection
open PowerSeries Finset

variable {K : Type*} [NormedField K] [CharZero K] [CompleteSpace K]
variable {c : K} {U : K⟦X⟧⟦X⟧} {u : K⟦X⟧}

omit [CompleteSpace K] in
theorem log_terms (h₀ : constantCoeff U = 0) (hU : ∀ n, constantCoeff (coeff n U) = 0)
    (n j : ℕ) :
    coeff j (coeff n (logOf (1-U))) =
      ∑ m ∈ range (j+1), algebraMap ℚ K (-1 / (m : ℚ)) * coeff j (coeff n (U^m)) := by
  rw [Axis.coeff_log_complement _ h₀, map_sum]
  have ha (q : ℚ) : algebraMap ℚ K⟦X⟧ q = C (algebraMap ℚ K q) := (RingHom.map_rat_algebraMap C q).symm
  simp_rw [ha, coeff_C_mul]
  let f := fun m : ℕ => algebraMap ℚ K (-1 / (m : ℚ)) * coeff j (coeff n (U^m))
  change ∑ m ∈ range (n+1), f m = ∑ m ∈ range (j+1), f m
  rcases le_total n j with h | h
  · refine sum_subset (range_mono (by omega)) ?_
    intro m _ hm
    have hlt : n < m := by simp only [mem_range] at hm; omega
    obtain ⟨g,hg⟩ := X_dvd_iff.mpr h₀
    simp only [f, hg, mul_pow, coeff_X_pow_mul', ite_eq_right (not_le.mpr hlt), map_zero, mul_zero]
  · symm
    refine sum_subset (range_mono (by omega)) ?_
    intro m _ hm
    have hlt : j < m := by simp only [mem_range] at hm; omega
    simp only [f, order_aux hU n j m hlt, mul_zero]

omit [CharZero K] [CompleteSpace K] in
theorem Eval.zero (h : Eval c U u) (hU : ∀ n, constantCoeff (coeff n U) = 0) :
    constantCoeff u = 0 := by
  have hh := h.sums 0
  simp only [coeff_zero_eq_constantCoeff_apply, hU, mul_zero] at hh
  exact hh.unique hasSum_zero

theorem Eval.log (h : Eval c U u) (h₀ : constantCoeff U = 0)
    (hU : ∀ n, constantCoeff (coeff n U) = 0) (j : ℕ) :
    HasSum (fun n => c^n * coeff j (coeff n (logOf (1-U)))) (coeff j (logOf (1-u))) := by
  rw [Axis.coeff_log_complement _ (h.zero hU)]
  let f (m n : ℕ) := algebraMap ℚ K (-1 / (m : ℚ)) * (c^n * coeff j (coeff n (U^m)))
  refine (hasSum_sum (s := range (j+1)) (f := f)
    (a := fun m => algebraMap ℚ K (-1 / (m : ℚ)) * coeff j (u^m))
    (fun m _ => ((h.pow m).sums j).mul_left _)).congr_fun ?_
  intro n
  rw [log_terms h₀ hU, Finset.mul_sum]
  apply sum_congr rfl
  intro m _
  exact mul_left_comm _ _ _

theorem Eval.of_log_zero (h : Eval c U u) (h₀ : constantCoeff U = 0)
    (hU : ∀ n, constantCoeff (coeff n U) = 0)
    (hs : ∀ j, HasSum (fun n => c^n * coeff j (coeff n (logOf (1-U)))) 0) :
    u = 0 := by
  have he : logOf (1-u) = 0 := PowerSeries.ext fun j => by
    rw [map_zero]; exact (h.log h₀ hU j).unique (hs j)
  have h₁ : constantCoeff (1-u) = 1 := by simp [h.zero hU]
  have hd := Axis.derivative_logOf_mul_self _ h₁
  rw [he, map_zero, zero_mul, map_sub, derivative_one, zero_sub, zero_eq_neg] at hd
  let : HasUniqueDiv K := .of_module_rat K
  apply derivative.ext
  · rw [map_zero, hd]
  · rw [map_zero, h.zero hU]

end Turns.Projection
