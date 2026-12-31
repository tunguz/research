import Turns.ReversalMomentBall
import Mathlib.Algebra.Polynomial.Eval.Degree

/-! # Strict ultrametric error after the first two permissible weights -/
noncomputable section
namespace Turns.ReversalMoment
open Finset IsUltrametricDist
open scoped Polynomial

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

private theorem sum_small {s : Finset ℕ} {f : ℕ → K} {r : ℝ}
    (hr : 0 < r) (hf : ∀ i ∈ s, ‖f i‖ < r) : ‖∑ i ∈ s, f i‖ < r := by
  induction s using Finset.induction_on with
  | empty => simpa using hr
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact (norm_add_le_max _ _).trans_lt (max_lt (hf i (mem_insert_self _ _))
      (ih fun j hj => hf j (mem_insert_of_mem hj)))

theorem two_weights (f : K[X]) (k : ℕ) (hl : ∀ n, n ≤ k → f.coeff n = 0)
    (hu : ∀ n, ‖f.coeff n‖ ≤ 1) {χ a : K} (hχ : 0 < ‖χ‖) (hs : ‖χ‖ < 1)
    (ha : ‖f.coeff (k+2) - a‖ < 1) :
    ‖f.eval χ - (χ^(k+1) * f.coeff (k+1) + χ^(k+2) * a)‖ < ‖χ‖^(k+2) := by
  let g := fun n => f.coeff n * χ ^ n
  have hz : ∑ n ∈ range (k+1), g n = 0 := Finset.sum_eq_zero fun i hi => by
    dsimp only [g]
    rw [hl i (by simp at hi;omega),zero_mul]
  have he : f.eval χ - (χ^(k+1) * f.coeff (k+1) + χ^(k+2) * a) =
      χ^(k+2)*(f.coeff (k+2)-a) +
        ∑ j ∈ range (f.natDegree + 1), g (k+3+j) := by
    rw [Polynomial.eval_eq_sum_range' (by omega : f.natDegree < k+3+(f.natDegree+1))]
    change (∑ i ∈ range _, g i) - _ = _
    rw [sum_range_add,sum_range_succ,sum_range_succ,hz]
    dsimp only [g]
    ring
  rw [he]
  apply (norm_add_le_max _ _).trans_lt
  refine max_lt ?_ (sum_small (pow_pos hχ _) ?_)
  · rw [norm_mul,norm_pow]
    exact mul_lt_of_lt_one_right (pow_pos hχ _) ha
  intro i _
  dsimp only [g]
  rw [norm_mul,norm_pow]
  exact (mul_le_of_le_one_left (by positivity) (hu _)).trans_lt
    ((pow_le_pow_of_le_one hχ.le hs.le (by omega : k+3 ≤ k+3+i)).trans_lt
      (by rw [pow_succ];exact mul_lt_of_lt_one_right (pow_pos hχ _) hs))

end Turns.ReversalMoment
