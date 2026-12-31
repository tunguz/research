import Turns.ReversalProjectionMomentsOrigin
import Turns.ReversalDecayScaled

/-!
# Uniform convergence of the logarithm, including its negative Laurent part

Every explicit degree N has denominator dividing N. Evaluating all five
small parameters along a ray of norm strictly less than 1 pays for this
denominator, even after dividing by 3. The cutoff works simultaneously
for every Laurent exponent and every sector.
-/
noncomputable section
namespace Turns.Reversal.ProjectionMoments.Pole.Explicit
open PowerSeries Filter Topology

variable {K : Type*} [NormedField K] [CharZero K] [IsUltrametricDist K]
    (S : Subring K) (hS : ∀ a ∈ S, ‖a‖ ≤ 1)
    {M B ρ ℓ p E q c : K} (hM : M ∈ S) (hB : B ∈ S) (hρ : ρ ∈ S) (hℓ : ℓ ∈ S)
    (hp : p ∈ S) (hE : E ∈ S) (hq : q ∈ S)

include hS hM hB hρ hℓ hp hE hq

theorem uniform_log (hc : ‖c‖ < 1) (h₃ : ‖(3:K)‖ < 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N in atTop, ∀ m j : ℕ,
      ‖coeff j (cleared M B (c*ρ) (c*ℓ) (c*p) (c*E) (c*q) N m) / 3‖ < ε := by
  obtain ⟨d,hd⟩ := exists_pow_lt_of_lt_one hε hc
  obtain ⟨N,hN⟩ := Decay.paid_denominator h₃ (norm_nonneg c) hc d
  filter_upwards [eventually_ge_atTop N, eventually_gt_atTop 0] with n hn hn' m j
  rw [cleared_homogeneous, coeff_C_mul, norm_div, div_lt_iff₀ (norm_pos_iff.mpr (by norm_num))]
  have ht := hS _ (cleared_both S hM hB hρ hℓ hp hE hq n m j).1
  apply lt_of_mul_lt_mul_left _ (norm_nonneg (n : K))
  rw [← norm_mul, mul_left_comm, norm_mul, norm_pow]
  calc
    _ ≤ ‖c‖^n := mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) _) ht
    _ ≤ _ := hN n hn n hn' le_rfl
    _ < _ := by
      rw [norm_mul, ← mul_assoc]
      have hpos : 0 < ‖(3:K)‖ * ‖(n:K)‖ :=
        mul_pos (norm_pos_iff.mpr (by norm_num)) (norm_pos_iff.mpr (Nat.cast_ne_zero.mpr hn'.ne'))
      convert mul_lt_mul_of_pos_right hd hpos using 1 <;> ring

theorem summable_log [CompleteSpace K] (hc : ‖c‖ < 1) (h₃ : ‖(3:K)‖ < 1)
    (m j : ℕ) :
    Summable (fun N : ℕ =>
      coeff j (nonnegative M B (c*ρ) (c*ℓ) (c*p) (c*E) (c*q) N m) / 3) := by
  apply (NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero _).mpr
  rw [Nat.cofinite_eq_atTop]
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [uniform_log S hS hM hB hρ hℓ hp hE hq hc h₃ hε] with n hn
  rw [dist_zero_right, nonnegative, Decay.PoleGroup.coeff_tail]
  exact hn m _

end Turns.Reversal.ProjectionMoments.Pole.Explicit
