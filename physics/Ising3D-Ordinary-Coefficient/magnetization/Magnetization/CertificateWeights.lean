import Magnetization.CertificatePercolation

/-!
# Summing the component weights

Here m is the number of vertices other than the root and b is half the
edge boundary. The geometric assumptions are stated separately from the
finite-sum estimate.
-/

noncomputable section

namespace Magnetization.Certificate.Inner

open Finset Real

/-- Rooted ordered tree counts for the first five sizes. -/
def trees (m : ℕ) : ℕ :=
  match m with
  | 0 => 1
  | 1 => 1
  | 2 => 2
  | 3 => 5
  | 4 => 14
  | _ => 0

/-- Half-boundary lower bounds in the cubic lattice. -/
def minBoundary (m : ℕ) : ℕ :=
  match m with
  | 0 => 3
  | 1 => 5
  | 2 => 7
  | 3 => 8
  | 4 => 10
  | _ => 11

variable {ι : Type*}

lemma small_cost (s : Finset ι) (m b : ι → ℕ)
    (hsmall : ∀ i ∈ s, m i < 5)
    (hcount : ∀ j < 5, (s.filter (fun i ↦ m i = j)).card ≤ 6 ^ j * trees j)
    (hbound : ∀ i ∈ s, minBoundary (m i) ≤ b i) :
    (∑ i ∈ s, P ^ m i * τ ^ (2 * b i)) ≤ small := by
  have hP : 0 ≤ P := by norm_num [P, q]
  have hτ : 0 ≤ τ := div_nonneg (sqrt_nonneg _) (by norm_num [δ])
  have hτ' : τ ≤ 1 := by
    rw [τ, div_le_iff₀ (by norm_num [δ]), δ]
    linarith only [sqrt_R_bounds.2]
  have hm : ∀ i ∈ s, m i ∈ range 5 := fun i hi ↦ mem_range.mpr (hsmall i hi)
  rw [← sum_fiberwise_of_maps_to hm]
  calc
    _ ≤ ∑ j ∈ range 5, ((6 : ℝ) ^ j * trees j) * (P ^ j * τ ^ (2 * minBoundary j)) := by
      refine sum_le_sum fun j hj ↦ ?_
      calc
        _ ≤ ∑ _i ∈ s.filter (fun i ↦ m i = j), P ^ j * τ ^ (2 * minBoundary j) := by
          refine sum_le_sum fun i hi ↦ ?_
          obtain ⟨his, rfl⟩ := mem_filter.mp hi
          exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hτ hτ'
            (Nat.mul_le_mul_left 2 (hbound i his))) (pow_nonneg hP _)
        _ ≤ _ := by
          rw [sum_const, nsmul_eq_mul]
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact_mod_cast hcount j (mem_range.mp hj)
    _ = small := by
      norm_num [sum_range_succ, trees, minBoundary, small]
      ring

/-- The cost hypothesis in the deletion induction follows from size and
boundary bounds and a joint probability estimate for the large clusters. -/
theorem component_cost (s : Finset ι) (m b n₁ n₂ n₃ : ι → ℕ)
    (hcount : ∀ j < 5, (s.filter (fun i ↦ m i = j)).card ≤ 6 ^ j * trees j)
    (hbound : ∀ i ∈ s, minBoundary (m i) ≤ b i)
    (horder : ∀ i ∈ s, 5 ≤ m i → m i = n₁ i + n₂ i + n₃ i ∧
      2 * b i + 2 * (n₁ i + 2 * n₂ i + 3 * n₃ i) = 6 * (m i + 1))
    (hmass : ∑ i ∈ s.filter (fun i ↦ 5 ≤ m i), q ^ (2 * b i) *
      ((1 - q) ^ n₁ i * (1 - q ^ 2) ^ n₂ i * (1 - q ^ 3) ^ n₃ i) ≤ 1) :
    z₀ * (∑ i ∈ s, P ^ m i * τ ^ (2 * b i)) ≤ δ := by
  let t := s.filter (fun i ↦ 5 ≤ m i)
  have ht (i) (hi : i ∈ t) := horder i (mem_filter.mp hi).1 (mem_filter.mp hi).2
  have hb (i) (hi : i ∈ t) : 22 ≤ 2 * b i := by
    obtain ⟨his, hmi⟩ := mem_filter.mp hi
    have hb' := hbound i his
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hmi
    rw [hk, Nat.add_comm] at hb'
    change 11 ≤ b i at hb'
    omega
  have hlarge := deletion_bound t n₁ n₂ n₃ (fun i ↦ 2 * b i)
    (fun i hi ↦ by rw [← (ht i hi).1]; exact (ht i hi).2) hb hmass
  have hs := small_cost (s.filter (fun i ↦ m i < 5)) m b
    (fun i hi ↦ (mem_filter.mp hi).2)
    (fun j hj ↦ (card_le_card (filter_subset_filter _ (filter_subset _ _))).trans (hcount j hj))
    (fun i hi ↦ hbound i (mem_filter.mp hi).1)
  refine le_trans ?_ hlarge.le
  apply mul_le_mul_of_nonneg_left _ (by norm_num [z₀, δ, P, q])
  rw [← sum_filter_add_sum_filter_not s (fun i ↦ m i < 5)]
  simp only [not_lt]
  exact add_le_add hs (sum_le_sum fun i hi ↦ by rw [(ht i hi).1])

end Magnetization.Certificate.Inner
