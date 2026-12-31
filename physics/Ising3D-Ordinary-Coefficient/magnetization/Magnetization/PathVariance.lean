import Magnetization.SpinLaws

/-!
# Variance of a path average

Marginalizing over the spins in a marked set preserves all the centered
two-point functions along a path in that set, including the diagonal terms.
-/

namespace Magnetization.SpinGraph
open Ising3D Finset

variable {V : Type} [DecidableEq V]

theorem law_sum (E : Finset (V × V)) (K h : ℝ) (A T : Finset V) (f : Finset V → ℝ) :
    ∑ u ∈ T.powerset, f u * law E K h A T u =
      (∑ s ∈ A.powerset, f (s ∩ T) * boltz E K h A s) / part E K h A := by
  simp only [law, marg, ← mul_div_assoc, ← Finset.sum_div, Finset.mul_sum]
  rw [Finset.sum_comm]
  congr 1
  refine sum_congr rfl fun s _ => ?_
  have hs : s ∩ T ∈ T.powerset := mem_powerset.mpr inter_subset_right
  simp [mul_ite, hs]

private theorem centered_pair (E : Finset (V × V)) (K h : ℝ) (A : Finset V) (m : ℝ)
    (i j : V) (hi : mean E K h A i = m) (hj : mean E K h A j = m) :
    (∑ s ∈ A.powerset, (m - spin s i) * (m - spin s j) * boltz E K h A s) /
      part E K h A = cov E K h A i j := by
  calc
    _ = (pairNum E K h A i j - m * meanNum E K h A i - m * meanNum E K h A j +
          m ^ 2 * part E K h A) / part E K h A := by
      congr 1
      simp only [pairNum, meanNum, part, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun s _ => ?_
      ring
    _ = _ := by
      rw [add_div, sub_div, sub_div, mul_div_assoc, mul_div_assoc, mul_div_assoc,
        div_self (part_pos E K h A).ne', cov, mean, mean]
      unfold mean at hi hj
      rw [hi, hj]
      ring

theorem path_variance (E : Finset (V × V)) (K h : ℝ) (A T : Finset V) (ht : T ⊆ A)
    (m : ℝ) (hm : ∀ i ∈ A, mean E K h A i = m)
    (R : ℕ) (p : ℕ → V) (hp : ∀ i ∈ range (R + 1), p i ∈ T) :
    (∑ u ∈ T.powerset, (m - (∑ i ∈ range (R + 1), spin u (p i)) / ((R : ℝ) + 1)) ^ 2 *
        law E K h A T u) =
      (∑ i ∈ range (R + 1), ∑ j ∈ range (R + 1), cov E K h A (p i) (p j)) /
        ((R : ℝ) + 1) ^ 2 := by
  calc
    _ = ∑ u ∈ T.powerset,
        (∑ i ∈ range (R + 1), ∑ j ∈ range (R + 1),
          (m - spin u (p i)) * (m - spin u (p j))) * law E K h A T u / ((R : ℝ) + 1) ^ 2 := by
      refine sum_congr rfl fun u _ => ?_
      simp only [← mul_sum, ← sum_mul, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul,
        Nat.cast_add, Nat.cast_one]
      have hr : (R : ℝ) + 1 ≠ 0 := by positivity
      field_simp
    _ = (∑ i ∈ range (R + 1), ∑ j ∈ range (R + 1), ∑ u ∈ T.powerset,
          (m - spin u (p i)) * (m - spin u (p j)) * law E K h A T u) / ((R : ℝ) + 1) ^ 2 := by
      simp only [sum_mul]
      rw [← Finset.sum_div, sum_comm]
      congr 1
      exact sum_congr rfl fun i _ => sum_comm
    _ = _ := by
      congr 1
      refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
      rw [law_sum E K h A T (fun u => (m - spin u (p i)) * (m - spin u (p j))),
        ← centered_pair E K h A m _ _ (hm _ (ht (hp i hi))) (hm _ (ht (hp j hj)))]
      simp [spin, hp i hi, hp j hj]

end Magnetization.SpinGraph
