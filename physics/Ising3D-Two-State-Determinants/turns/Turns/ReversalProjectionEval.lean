import Turns.ReversalProjectionLog
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Evaluation after expansion at infinity

An outer power counts total parameter degree. An inner power counts degree in
the reciprocal coordinate at infinity. Evaluation is performed separately in
each inner degree. Only these individual series require convergence.
-/
noncomputable section
namespace Turns.Projection
open PowerSeries Finset

variable {K : Type*} [NormedField K] [CompleteSpace K]

/-- Evaluation of all coefficients in the reciprocal coordinate by absolutely
convergent sums in the parameter degree. -/
structure Eval (c : K) (U : K⟦X⟧⟦X⟧) (u : K⟦X⟧) : Prop where
  abs : ∀ j, Summable fun n => ‖c ^ n * coeff j (coeff n U)‖
  sums : ∀ j, HasSum (fun n => c ^ n * coeff j (coeff n U)) (coeff j u)

variable {c : K} {U V : K⟦X⟧⟦X⟧} {u v : K⟦X⟧}

theorem eval_exists (hc : ‖c‖ < 1) (h : ∀ n j, ‖coeff j (coeff n U)‖ ≤ 1) :
    ∃ u, Eval c U u := by
  have hs (j : ℕ) : Summable fun n => ‖c ^ n * coeff j (coeff n U)‖ := by
    apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      _ (summable_geometric_of_lt_one (norm_nonneg _) hc)
    intro n
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) _) (h n j)
  refine ⟨PowerSeries.mk (fun j => ∑' n, c ^ n * coeff j (coeff n U)), hs, fun j => ?_⟩
  rw [coeff_mk]
  exact (hs j).of_norm.hasSum

omit [CompleteSpace K] in
private theorem mul_terms (c : K) (U V : K⟦X⟧⟦X⟧) (j n : ℕ) :
    c^n * coeff j (coeff n (U*V)) =
      ∑ ab ∈ antidiagonal j, ∑ ik ∈ antidiagonal n,
        (c^ik.1 * coeff ab.1 (coeff ik.1 U)) * (c^ik.2 * coeff ab.2 (coeff ik.2 V)) := by
  rw [coeff_mul, map_sum, Finset.mul_sum, sum_comm (s := antidiagonal j)]
  apply sum_congr rfl
  intro ik hik
  rw [coeff_mul, Finset.mul_sum, ← mem_antidiagonal.mp hik, pow_add]
  apply sum_congr rfl
  intros
  ring

set_option maxHeartbeats 1200000 in
theorem Eval.mul (h : Eval c U u) (g : Eval c V v) : Eval c (U*V) (u*v) := by
  let f (ab : ℕ × ℕ) (n : ℕ) := ∑ ik ∈ antidiagonal n,
    (c^ik.1 * coeff ab.1 (coeff ik.1 U)) * (c^ik.2 * coeff ab.2 (coeff ik.2 V))
  have hs (ab : ℕ × ℕ) : Summable fun n => ‖f ab n‖ :=
    summable_norm_sum_mul_antidiagonal_of_summable_norm
      (f := fun n => c^n * coeff ab.1 (coeff n U))
      (g := fun n => c^n * coeff ab.2 (coeff n V)) (h.abs ab.1) (g.abs ab.2)
  constructor
  · intro j
    simp_rw [mul_terms]
    exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun n => norm_sum_le (antidiagonal j) (fun ab => f ab n))
      (summable_sum (s := antidiagonal j) (f := fun ab n => ‖f ab n‖) (fun ab _ => hs ab))
  · intro j
    rw [coeff_mul]
    refine (hasSum_sum (s := antidiagonal j) (a := fun ab => coeff ab.1 u * coeff ab.2 v) (f := f) ?_).congr_fun (mul_terms c U V j)
    intro ab _
    rw [← (h.sums ab.1).tsum_eq, ← (g.sums ab.2).tsum_eq,
      tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
      (f := fun n => c^n * coeff ab.1 (coeff n U))
      (g := fun n => c^n * coeff ab.2 (coeff n V)) (h.abs ab.1) (g.abs ab.2)]
    exact (hs ab).of_norm.hasSum

theorem Eval.pow (h : Eval c U u) (m : ℕ) : Eval c (U^m) (u^m) := by
  induction m with
  | zero =>
    rw [pow_zero, pow_zero]
    have hh (j : ℕ) : HasSum (fun n : ℕ => c^n * coeff j (coeff n (1 : K⟦X⟧⟦X⟧))) (coeff j 1) := by
      refine (hasSum_ite_eq 0 _).congr_fun ?_
      intro n
      by_cases hn : n = 0 <;> simp [hn]
    refine ⟨fun j => ?_, hh⟩
    rw [show (fun n : ℕ => ‖c^n * coeff j (coeff n (1 : K⟦X⟧⟦X⟧))‖) =
       fun n => if n = 0 then ‖coeff j (1 : K⟦X⟧)‖ else 0 by
        funext n; by_cases hn : n = 0 <;> simp [hn]]
    exact (hasSum_ite_eq 0 _).summable
  | succ m ih =>
    rw [pow_succ, pow_succ]
    exact ih.mul h

omit [CompleteSpace K] in
theorem order_aux (hU : ∀ n, constantCoeff (coeff n U) = 0)
    (n j m : ℕ) (hj : j < m) : coeff j (coeff n (U^m)) = 0 := by
  induction m generalizing n j with
  | zero => omega
  | succ m ih =>
    rw [pow_succ, coeff_mul, map_sum]
    apply sum_eq_zero
    intro ik _
    rw [coeff_mul]
    apply sum_eq_zero
    intro ab hab
    have ht := mem_antidiagonal.mp hab
    by_cases hb : ab.2 = 0
    · rw [hb, coeff_zero_eq_constantCoeff_apply, hU, mul_zero]
    · rw [ih _ _ (by omega), zero_mul]

end Turns.Projection
