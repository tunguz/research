import Magnetization.CertificateInner

/-!
# Percolation estimates on the inner circle

The algebraic estimates here use counts of sites with one, two, or three
earlier neighbours in the ordering of a cluster from Section 5.
-/

noncomputable section

namespace Magnetization.Certificate.Inner

open Real

/-- Bound the product of the opening probabilities. The exponent of √D
is (b-6)/2 in terms of the edge boundary b. -/
theorem opening_probability (n₁ n₂ n₃ : ℕ) :
    P ^ (n₁ + n₂ + n₃) ≤ (1 - q) ^ n₁ * (1 - q ^ 2) ^ n₂ *
      (1 - q ^ 3) ^ n₃ * (√D) ^ (2 * n₁ + n₂) := by
  have hD : 0 ≤ D := by norm_num [D, q]
  have hp : 0 ≤ P := by norm_num [P, q]
  have h1 : P = (1 - q) * (√D) ^ 2 := by
    rw [sq_sqrt hD, P, D]
    ring
  have h2 : P ≤ (1 - q ^ 2) * √D := by
    have h' : (1.36 : ℝ) ≤ √D :=
      (le_sqrt (by norm_num) hD).2 (by norm_num [D, q])
    exact le_trans (by norm_num [P, q])
      (mul_le_mul_of_nonneg_left h' (show 0 ≤ 1 - q ^ 2 by norm_num [q]))
  calc
    _ = P ^ n₁ * P ^ n₂ * P ^ n₃ := by rw [pow_add, pow_add]
    _ ≤ P ^ n₁ * ((1 - q ^ 2) * √D) ^ n₂ * P ^ n₃ := by gcongr
    _ = _ := by
      rw [show P ^ n₁ = ((1 - q) * (√D) ^ 2) ^ n₁ by rw [h1],
        mul_pow, mul_pow, pow_add, pow_mul, P]
      ring

/-- The boundary penalty in the percolation comparison is largest at b = 22. -/
theorem boundary_loss (k : ℕ) :
    τ ^ (22 + 2 * k) * (√D) ^ (8 + k) ≤ large * q ^ (22 + 2 * k) := by
  have hD : 0 ≤ D := by norm_num [D, q]
  have hq : 0 < q := by norm_num [q]
  have hτ : 0 ≤ τ := div_nonneg (sqrt_nonneg _) (by norm_num [δ])
  have hs : τ ^ 2 * √D ≤ q ^ 2 := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, sq_sqrt hD, ← pow_mul, ← pow_mul]
    exact geometric_decay.le
  calc
    _ = τ ^ 22 * D ^ 4 * (τ ^ 2 * √D) ^ k := by
      rw [pow_add, pow_add _ 8, pow_mul, show (8 : ℕ) = 2 * 4 by decide, pow_mul,
        sq_sqrt hD, mul_pow]
      ring
    _ ≤ τ ^ 22 * D ^ 4 * (q ^ 2) ^ k := by gcongr
    _ = _ := by rw [large, pow_add q, pow_mul q, div_pow]; field_simp

/-- For a large cluster the cost is bounded by a uniform constant times
the probability of the explicit witness event in the proof. -/
theorem cluster_comparison {n₁ n₂ n₃ b : ℕ}
    (he : b + 2 * (n₁ + 2 * n₂ + 3 * n₃) = 6 * (n₁ + n₂ + n₃ + 1))
    (hb : 22 ≤ b) :
    P ^ (n₁ + n₂ + n₃) * τ ^ b ≤ large *
      (q ^ b * ((1 - q) ^ n₁ * (1 - q ^ 2) ^ n₂ * (1 - q ^ 3) ^ n₃)) := by
  have hτ : 0 ≤ τ := div_nonneg (sqrt_nonneg _) (by norm_num [δ])
  have h₁ : 0 ≤ 1 - q := by norm_num [q]
  have h₂ : 0 ≤ 1 - q ^ 2 := by norm_num [q]
  have h₃ : 0 ≤ 1 - q ^ 3 := by norm_num [q]
  have h : τ ^ b * (√D) ^ (2 * n₁ + n₂) ≤ large * q ^ b := by
    let k := 2 * n₁ + n₂ - 8
    rw [show b = 22 + 2 * k by unfold k; omega, show 2 * n₁ + n₂ = 8 + k by unfold k; omega]
    exact boundary_loss k
  have hleft := mul_le_mul_of_nonneg_right (opening_probability n₁ n₂ n₃)
    (pow_nonneg hτ b)
  have hright := mul_le_mul_of_nonneg_right h
    (show 0 ≤ (1 - q) ^ n₁ * (1 - q ^ 2) ^ n₂ * (1 - q ^ 3) ^ n₃ by positivity)
  exact hleft.trans (by convert hright using 1 <;> ring)

/-- Sum over the large clusters. The mass condition expresses disjointness
of the witness events, each of which forces the root cluster to be specified. -/
theorem deletion_bound {ι : Type*} (s : Finset ι) (n₁ n₂ n₃ b : ι → ℕ)
    (he : ∀ i ∈ s, b i + 2 * (n₁ i + 2 * n₂ i + 3 * n₃ i) =
      6 * (n₁ i + n₂ i + n₃ i + 1))
    (hb : ∀ i ∈ s, 22 ≤ b i)
    (hmass : ∑ i ∈ s, q ^ b i *
      ((1 - q) ^ n₁ i * (1 - q ^ 2) ^ n₂ i * (1 - q ^ 3) ^ n₃ i) ≤ 1) :
    z₀ * (small + ∑ i ∈ s, P ^ (n₁ i + n₂ i + n₃ i) * τ ^ b i) < δ := by
  have hz : 0 ≤ z₀ := by norm_num [z₀, δ, P, q]
  have hlarge : 0 ≤ large := by
    have hD : 0 ≤ D := by norm_num [D, q]
    unfold large
    positivity
  refine lt_of_le_of_lt ?_ (deletion_slack.1.trans deletion_slack.2)
  apply mul_le_mul_of_nonneg_left _ hz
  apply add_le_add_right
  refine (Finset.sum_le_sum fun i hi ↦ cluster_comparison (he i hi) (hb i hi)).trans ?_
  rw [← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left hmass hlarge).trans_eq (mul_one _)

end Magnetization.Certificate.Inner
