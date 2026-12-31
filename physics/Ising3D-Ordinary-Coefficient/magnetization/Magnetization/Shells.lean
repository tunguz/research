import Ising.Shared.Foundations.Prelude

/-!
# Shells crossed by a long connection

In Appendix A one site is chosen at each distance from the origin. The
reverse triangle inequality bounds the Green function along this list by
a kernel in the difference of the shell indices.
-/

namespace Magnetization

open Finset

/-- Sum of the comparison kernel over all ordered pairs of shells. -/
noncomputable def shellSum (R : ℕ) : ℝ :=
  ∑ i ∈ range (R + 1), ∑ j ∈ range (R + 1), 1 / (1 + |(i : ℝ) - j|)

/-- For fixed `i`, there are at most two shells at any given distance. -/
private theorem shell_row {i R : ℕ} (hi : i ∈ range (R + 1)) :
    (∑ j ∈ range (R + 1), 1 / (1 + |(i : ℝ) - j|)) ≤ 2 * (harmonic (R + 1) : ℝ) := by
  let e (j : ℕ) := (Nat.dist i j, decide (j ≤ i))
  calc
    _ ≤ ∑ p ∈ range (R + 1) ×ˢ (univ : Finset Bool), 1 / (1 + (p.1 : ℝ)) := by
      apply sum_le_sum_of_injOn e
      · intro j _ k _ he
        simp only [e, Nat.dist, Prod.mk.injEq, decide_eq_decide] at he
        omega
      · intro p hp
        obtain ⟨j, hj, rfl⟩ := mem_image.mp hp
        have := mem_range.mp hj
        have := mem_range.mp hi
        simp only [e, mem_product, mem_range, Nat.dist, mem_univ, and_true]
        omega
      · intro j _
        dsimp [e]
        rcases le_total i j with hij | hji
        · rw [Nat.dist_eq_sub_of_le hij, Nat.cast_sub hij, abs_sub_comm,
            abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hij))]
        · rw [Nat.dist_eq_sub_of_le_right hji, Nat.cast_sub hji,
            abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hji))]
      · intros; positivity
    _ = _ := by
      rw [sum_product]
      simp [harmonic, mul_sum, one_div, add_comm (1 : ℝ)]

/-- Averaging the kernel with equal mass per shell gives logarithmic loss
over inverse radius. -/
theorem shell_bound {R : ℕ} (hR : 0 < R) :
    shellSum R / ((R : ℝ) + 1)^2 ≤ 4 * (Real.log (Real.exp 1 * R) / R) := by
  have hr : 1 ≤ (R : ℝ) := by exact_mod_cast hR
  have hr' : 0 < (R : ℝ) := by positivity
  have hlog := Real.log_nonneg hr
  have hH : (harmonic (R + 1) : ℝ) ≤ 2 * (1 + Real.log R) := by
    rw [harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast, Nat.cast_add, Nat.cast_one]
    have hrec : ((R : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    linarith [harmonic_le_one_add_log R]
  rw [Real.log_mul (Real.exp_pos _).ne' hr'.ne', Real.log_exp]
  calc
    _ ≤ (∑ _i ∈ range (R+1), 2 * (harmonic (R+1) : ℝ)) / ((R : ℝ)+1)^2 :=
      div_le_div_of_nonneg_right (sum_le_sum fun _ hi => shell_row hi) (by positivity)
    _ = 2 * (harmonic (R+1) : ℝ) / ((R : ℝ)+1) := by
      rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      field_simp
    _ ≤ 2 * (2 * (1 + Real.log R)) / (R : ℝ) := by
      have hden : (R : ℝ) ≤ R + 1 := by linarith
      gcongr
    _ = _ := by ring

/-- A kernel with Green function decay has the same averaged bound along
any list containing one point from each shell. -/
theorem shell_green_bound {X : Type*} [PseudoMetricSpace X] {C : ℝ} {R : ℕ}
    (hR : 0 < R) (hC : 0 ≤ C) (o : X) (x : ℕ → X) (G : X → X → ℝ)
    (hx : ∀ i ∈ range (R+1), dist (x i) o = i)
    (hG : ∀ i ∈ range (R+1), ∀ j ∈ range (R+1),
      G (x i) (x j) ≤ C / (1 + dist (x i) (x j))) :
    (∑ i ∈ range (R+1), ∑ j ∈ range (R+1), G (x i) (x j)) / ((R:ℝ)+1)^2 ≤
      C * (4 * (Real.log (Real.exp 1 * R) / R)) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (shell_bound hR) hC)
  rw [← mul_div_assoc, shellSum, mul_sum]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine sum_le_sum fun i hi => ?_
  rw [mul_sum]
  refine sum_le_sum fun j hj => (hG i hi j hj).trans ?_
  rw [← mul_div_assoc, mul_one]
  have h := abs_dist_sub_le (x i) (x j) o
  rw [hx i hi, hx j hj] at h
  exact div_le_div_of_nonneg_left hC (by positivity) (by linarith)

end Magnetization
