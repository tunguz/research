import Magnetization.Model
import Magnetization.Scales
import Magnetization.Entropy
import Magnetization.LinearError

/-! # Summing the errors of the individual frequency groups -/
open Polynomial
noncomputable section
namespace Magnetization

def blockCost (n a : ℝ) : ℝ :=
  a^2 / n * max (a / Real.sqrt n) (Real.sqrt n / a) *
    Real.exp (-0.004 * n * entropy (a / n))

theorem blockCost_le {n a : ℝ} (hn : 0 < n) (ha : 0 < a) (han : a ≤ n) :
    blockCost n a ≤ weight (a / Real.sqrt n) :=
  inversion_weight_le hn ha (sq_le_entropy ⟨by positivity, (div_le_one hn).mpr han⟩)

/-- A single bound works for every finite truncation of the geometric scales. -/
theorem sum_cost :
    ∃ C : ℝ, 0 < C ∧ ∀ (n N : ℕ), 0 < n →
      (∀ i ∈ Finset.range N, (1.001:ℝ)^i ≤ n) →
      (∑ i ∈ Finset.range N, blockCost n (1.001^i)) ≤ C := by
  obtain ⟨C,hC,hs⟩ := scale_sum_bound
  refine ⟨C,hC,fun n N hn ha => ?_⟩
  have h1 : 1 ≤ Real.sqrt n := Real.one_le_sqrt.mpr (by exact_mod_cast hn)
  exact le_trans (Finset.sum_le_sum (fun i hi =>
    blockCost_le (by positivity) (by positivity) (ha i hi))) (hs _ h1 N)

theorem sum_extraction_errors {n N : ℕ} (hn : 0 < n)
    (T : ℕ → ℝ[X]) (hT : row n = 1 + ∑ i ∈ Finset.range N, T i)
    (k : ℕ) (y : ℝ) (D : ℝ)
    (hb : ∀ i ∈ Finset.range N,
      |extract n k (T i) - (T i).eval y| ≤ D * blockCost n (1.001^i)) :
    |entry n k - (row n).eval y| ≤ D * ∑ i ∈ Finset.range N, blockCost n (1.001^i) := by
  have h1 : extract n k 1 = 1 := by simpa using extract_C hn k 1
  rw [← extract_row hn, hT, map_add, h1, eval_add, eval_one, add_sub_add_left_eq_sub,
    map_sum, eval_finsetSum, ← Finset.sum_sub_distrib, Finset.mul_sum]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hb)

/-- The error bound for the geometric groups, including the initial group. -/
def BlockEstimate : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n →
    ∃ (N : ℕ) (T : ℕ → ℝ[X]), (row n = 1 + ∑ i ∈ Finset.range N, T i) ∧
      (∀ i ∈ Finset.range N, (1.001:ℝ)^i ≤ n) ∧
      ∀ y ∈ Set.Icc (0:ℝ) (3/4), ∀ i ∈ Finset.range N,
        |extract n (column n y) (T i) - (T i).eval y| ≤
          C * response (1 / Real.sqrt n) * blockCost n (1.001^i)

theorem BlockEstimate.transfer (h : BlockEstimate)
    (hΔ : ∀ n : ℕ, 0 < n → 0 ≤ response (1 / Real.sqrt n)) :
    ∃ A : ℝ, 0 < A ∧ ∀ n : ℕ, 0 < n → ∀ y ∈ Set.Icc (0:ℝ) (3/4),
      |entry n (column n y) - (row n).eval y| ≤ A * response (1 / Real.sqrt n) := by
  obtain ⟨C,hC,h⟩ := h
  obtain ⟨D,hD,hs⟩ := sum_cost
  refine ⟨C * D, by positivity, fun n hn y hy => ?_⟩
  obtain ⟨N,T,hT,ha,hb⟩ := h n hn
  have h0 := hΔ n hn
  exact (sum_extraction_errors hn T hT _ _ _ (hb y hy)).trans
    ((mul_le_mul_of_nonneg_left (hs n N hn ha) (by positivity)).trans_eq (by ring))

end Magnetization
