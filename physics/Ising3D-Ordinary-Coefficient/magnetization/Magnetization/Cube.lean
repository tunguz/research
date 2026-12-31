import Ising.Shared.Foundations.Prelude

/-!
# Green kernel on a lattice cube

The number of points in each successive shell of a three-dimensional cube
is quadratic in its radius. The inverse-distance comparison in Appendix A
therefore gives a quadratic bound on each row sum.
-/

namespace Magnetization

open Finset

/-- Lattice cube of radius `R` in the supremum norm. -/
def cube (R : ℕ) : Finset (Fin 3 → ℤ) :=
  Fintype.piFinset fun _ => Finset.Icc (-(R:ℤ)) R

theorem cube_mem {x : Fin 3 → ℤ} {R : ℕ} :
    x ∈ cube R ↔ ∀ i, -(R:ℤ) ≤ x i ∧ x i ≤ R := by
  simp [cube, Fintype.mem_piFinset]

theorem cube_card (R : ℕ) : (cube R).card = (2 * R + 1)^3 := by
  have hc : ((R : ℤ) + 1 + (R : ℤ)).toNat = 2 * R + 1 := by omega
  simp [cube, Fintype.card_piFinset, Int.card_Icc, hc]

theorem cube_mem_norm {x : Fin 3 → ℤ} {R : ℕ} : x ∈ cube R ↔ ‖x‖ ≤ R := by
  rw [cube_mem, pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ (R : ℝ))]
  simp only [Int.norm_eq_abs, abs_le]
  exact_mod_cast Iff.rfl

/-- The sum over a single cube, grouped by integer radius. -/
theorem cube_kernel_bound (R : ℕ) :
    (∑ x ∈ cube R, 1 / (1 + ‖x‖)) ≤ 1 + 13 * (R : ℝ) * (R + 1) := by
  induction R with
  | zero =>
    calc
      _ ≤ ∑ _x ∈ cube 0, (1 : ℝ) := by
        refine sum_le_sum fun x _ => ?_
        exact div_le_self zero_le_one (by linarith [norm_nonneg x])
      _ = _ := by simp [cube_card]
  | succ R ih =>
    have hsub : cube R ⊆ cube (R+1) := by
      intro x hx
      rw [cube_mem_norm, Nat.cast_succ]
      linarith [cube_mem_norm.mp hx]
    have hcard : ((cube (R+1) \ cube R).card : ℝ) ≤ 26 * (1 + (R : ℝ))^2 := by
      rw [card_sdiff_of_subset hsub, Nat.cast_sub (card_le_card hsub), cube_card, cube_card]
      push_cast
      nlinarith [Nat.cast_nonneg (α := ℝ) R]
    have hs : (∑ x ∈ cube (R+1) \ cube R, 1 / (1 + ‖x‖)) ≤ 26 * (1 + (R : ℝ)) := by
      calc
        _ ≤ ∑ _x ∈ cube (R+1) \ cube R, 1 / (1 + (R : ℝ)) := by
          refine sum_le_sum fun x hx => ?_
          have h := lt_of_not_ge (mt cube_mem_norm.mpr (mem_sdiff.mp hx).2)
          exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
        _ = ((cube (R+1) \ cube R).card : ℝ) / (1 + (R : ℝ)) := by
          rw [sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one]
        _ ≤ _ := by
          rw [div_le_iff₀ (by positivity : 0 < 1 + (R : ℝ))]
          linarith
    rw [← sum_sdiff hsub, Nat.cast_succ]
    linarith

/-- Translate a row from the cube of radius `R` into the cube of radius `2R`. -/
private theorem cube_row_bound {R : ℕ} (hR : 0 < R) {i : Fin 3 → ℤ} (hi : i ∈ cube R) :
    (∑ j ∈ cube R, 1 / (1 + dist i j)) ≤ 80 * (R : ℝ)^2 := by
  calc
    _ ≤ ∑ x ∈ cube (2*R), 1 / (1 + ‖x‖) := by
      apply sum_le_sum_of_injOn (fun j => i - j)
      · exact fun _ _ _ _ h => sub_right_injective h
      · intro x hx
        obtain ⟨j, hj, rfl⟩ := mem_image.mp hx
        rw [cube_mem_norm, Nat.cast_mul, Nat.cast_ofNat]
        linarith [norm_sub_le i j, cube_mem_norm.mp hi, cube_mem_norm.mp hj]
      · intro j _
        rw [dist_eq_norm]
      · intros; positivity
    _ ≤ _ := by
      have hb := cube_kernel_bound (2*R)
      have hr : 1 ≤ (R : ℝ) := by exact_mod_cast hR
      push_cast at hb
      nlinarith

/-- Summing the inverse-distance comparison over ordered pairs in a cube. -/
theorem cube_bound {R : ℕ} (hR : 0 < R) :
    (∑ i ∈ cube R, ∑ j ∈ cube R, 1 / (1 + dist i j)) ≤
      1000 * (R : ℝ)^2 * ((R : ℝ) + 1)^3 := by
  calc
    _ ≤ ∑ _i ∈ cube R, 80 * (R : ℝ)^2 :=
      sum_le_sum fun _ hi => cube_row_bound hR hi
    _ = (2 * (R : ℝ) + 1)^3 * (80 * (R : ℝ)^2) := by
      rw [sum_const, nsmul_eq_mul, cube_card]
      push_cast
      rfl
    _ ≤ (2 * ((R : ℝ) + 1))^3 * (125 * (R : ℝ)^2) := by
      have : 2 * (R : ℝ) + 1 ≤ 2 * (R + 1 : ℝ) := by linarith
      gcongr; norm_num
    _ = _ := by ring

end Magnetization
