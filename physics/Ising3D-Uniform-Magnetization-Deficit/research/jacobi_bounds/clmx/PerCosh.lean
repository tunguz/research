import PerBase
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
A finite-volume quadratic upper bound. Spin reversal makes the partition
function a positive mixture of hyperbolic cosines. After subtracting the
zero-field value all powers in each cosine are at least quadratic.
-/

noncomputable section
namespace Ising3D.Per
open ConstructiveQFT.Model.Ising3D.ScalingLimit DSS

private theorem cosh_tail (x : ℝ) :
    HasSum (fun k : ℕ => x ^ (2 * (k+1)) / ((2 * (k+1)).factorial : ℝ))
      (Real.cosh x - 1) := by
  apply (hasSum_nat_add_iff (f := fun k => x ^ (2*k) / ((2*k).factorial : ℝ)) 1).mpr
  simpa using Real.hasSum_cosh x

private theorem cosh_scale (x t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    Real.cosh (t*x) - 1 ≤ t^2 * (Real.cosh x - 1) := by
  refine hasSum_le (fun k => ?_) (cosh_tail (t*x)) ((cosh_tail x).mul_left (t^2))
  rw [mul_pow, mul_div_assoc]
  refine mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one ht ht1 (by omega)) ?_
  exact div_nonneg (Even.pow_nonneg (even_two_mul _) x) (Nat.cast_nonneg _)

open scoped Classical
variable {V : Type} [Fintype V]

private theorem part_cosh (K : V → V → ℝ) (h : ℝ) :
    part K (fun _ => h) =
      ∑ σ : V → Bool, mass K 0 σ * Real.cosh (h * ∑ i, sgn (σ i)) := by
  have he (a : V → ℝ) :
      part K a = ∑ σ : V → Bool, mass K 0 σ * Real.exp (∑ i, a i * sgn (σ i)) := by
    simp only [← mass_field_add, zero_add, part]
  calc
    _ = (part K (fun _ => h) + part K (-(fun _ => h))) / 2 := by rw [part_neg]; ring
    _ = _ := by
      rw [he, he, ← Finset.sum_add_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun σ _ => ?_
      simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, ← Finset.mul_sum,
        Real.cosh_eq]
      ring

private theorem part_scale (K : V → V → ℝ) (H t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    part K (fun _ => t * H) - part K (fun _ => 0) ≤
      t^2 * (part K (fun _ => H) - part K (fun _ => 0)) := by
  rw [part_cosh, part_cosh K H]
  change _ - (∑ σ, mass K 0 σ) ≤ _ * (_ - ∑ σ, mass K 0 σ)
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun σ _ => ?_
  rw [mul_assoc t H]
  have h := mul_le_mul_of_nonneg_left
    (cosh_scale (H * ∑ i, sgn (σ i)) t ht ht1) (mass_pos K 0 σ).le
  linarith only [h]

/-- Quadratic field response on every finite torus, with no estimate on
the extent of the linear-response regime. -/
theorem lp_scale_le (n : ℕ) [NeZero n] (H t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    lp n (t*H) - lp n 0 ≤ t^2 * (Real.exp (lp n H - lp n 0) - 1) := by
  have hz (u : ℝ) : 0 < Z n u := part_pos _ _
  unfold lp
  rw [← Real.log_div (hz _).ne' (hz _).ne', Real.exp_sub,
    Real.exp_log (hz _), Real.exp_log (hz _)]
  refine (Real.log_le_sub_one_of_pos (div_pos (hz _) (hz _))).trans ?_
  rw [div_sub_one (hz _).ne', div_sub_one (hz _).ne', ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (part_scale (J n) H t ht ht1) (hz _).le

end Ising3D.Per

#print axioms Ising3D.Per.lp_scale_le

