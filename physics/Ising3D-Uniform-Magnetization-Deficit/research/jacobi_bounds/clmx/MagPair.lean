import MagNum

/-! A comparison of partition function ratios for signed perturbations,
using pointwise multiplication of two spin configurations. -/

noncomputable section
namespace Ising3D.Per
open ConstructiveQFT.Model.Ising3D.ScalingLimit FiniteSpin

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]

private theorem paired_partition (term : E → V → ℕ) (x y : E → ℝ) :
    numerator Finset.univ term x 0 * numerator Finset.univ term y 0 =
      ∑ τ : V → Bool, numerator Finset.univ term
        (fun e => y e + x e * monomial (term e) τ) 0 := by
  simp only [numerator, monomial_zero, mul_one]
  rw [Finset.mul_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.sum_mul, ← Fintype.sum_bijective (multiplySpins σ)
    (multiplySpins_involutive σ).bijective _ _ (fun _ => rfl)]
  refine Finset.sum_congr rfl fun τ _ => ?_
  unfold boltzmann
  rw [← Real.exp_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [monomial_multiply]
  ring

private theorem paired_abs_le (x y u v t : ℝ) (hxy : |x| ≤ y) (huv : |u| ≤ v)
    (ht : |t| = 1) : |y + (x + u) * t| ≤ y + v + x * t := by
  have hx : |x * t| ≤ y := by rwa [abs_mul, ht, mul_one]
  have h0 : 0 ≤ y + x * t := neg_le_iff_add_nonneg'.mp (abs_le.mp hx).1
  rw [add_mul, ← add_assoc, add_right_comm y v]
  refine (abs_add_le _ _).trans ?_
  rw [abs_of_nonneg h0, abs_mul, ht, mul_one]
  exact add_le_add_right huv _

/-- An increment of signed couplings raises the partition function by at
most the factor obtained with dominating nonnegative couplings and increments. -/
theorem signed_pair (term : E → V → ℕ) (x y u v : E → ℝ)
    (hxy : ∀ e, |x e| ≤ y e) (huv : ∀ e, |u e| ≤ v e) :
    numerator Finset.univ term (x + u) 0 * numerator Finset.univ term y 0 ≤
      numerator Finset.univ term x 0 * numerator Finset.univ term (y + v) 0 := by
  rw [paired_partition, paired_partition]
  refine Finset.sum_le_sum fun τ _ => ?_
  refine (le_abs_self _).trans (num_bound_le _ _ _ _ ?_ _)
  intro e _
  exact paired_abs_le _ _ _ _ _ (hxy e) (huv e) (monomial_abs (term e) τ)

end Ising3D.Per
