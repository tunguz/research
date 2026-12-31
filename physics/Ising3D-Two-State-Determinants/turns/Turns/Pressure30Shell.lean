import Turns.PressureGhostBox
import Turns.PressureResidues
import Turns.PressureTransferShell
import Ising.Shared.Consequences.Arithmetic.ModRule

/-!
# Rotation of the order-fifteen shell

Cyclic permutation of the axes groups the noncubic boxes into triples.
Only the cubes of side five and six can contribute modulo nine when
each individual box term is a multiple of three.
-/

namespace Turns.Pressure.Degree30

open Ising3D Finset

set_option maxRecDepth 3200 in
/-- The contribution of the two fixed boxes to the shell modulo nine. -/

theorem shell_non_cube (f : (Fin 3 → ℕ) → ℤ) (hs : ∀ m, f (fun i ↦ m (i + 1)) = f m)
    (hd : ∀ m, (3 : ℤ) ∣ f m) :
    (9 : ℤ) ∣ (∑ m ∈ cubAG_shell 15, cubAG_beta 15 m * f m) -
      (f (fun _ ↦ 6) - 10 * f (fun _ ↦ 5)) := by
  let c (m : Fin 3 → ℕ) := fun i : Fin 3 ↦ m (i + 1)
  have hc (m) : c (c (c m)) = m := by
    funext i
    fin_cases i <;> rfl
  have ht (m) : cubAG_t 15 (c m) = cubAG_t 15 m := by
    change (15 : ℕ) + (3 : ℤ) - ((m 1 : ℤ) + m 2 + m 0) = _
    rw [cubAG_t]
    ring
  let C : Finset (Fin 3 → ℕ) := {fun _ ↦ 6, fun _ ↦ 5}
  have hsub : C ⊆ cubAG_shell 15 := by
    intro m hm
    simp only [C, mem_insert, mem_singleton] at hm
    rcases hm with rfl | rfl <;> rw [cubAG_mem_shell] <;> decide
  have hsum : (∑ m ∈ C, cubAG_beta 15 m * f m) =
      f (fun _ ↦ 6) - 10 * f (fun _ ↦ 5) := by
    have hne : (fun _ : Fin 3 ↦ (6 : ℕ)) ≠ (fun _ ↦ 5) := by decide
    have h6 : cubAG_beta 15 (fun _ ↦ 6) = 1 := by decide
    have h5 : cubAG_beta 15 (fun _ ↦ 5) = -10 := by decide
    rw [sum_pair hne, h6, h5]
    ring
  let T := cubAG_shell 15 \ C
  have hT (m) (hm : m ∈ T) : c m ∈ T := by
    obtain ⟨h, hn⟩ := mem_sdiff.mp hm
    refine mem_sdiff.mpr ⟨?_, fun hcm ↦ hn ?_⟩
    · rw [cubAG_mem_shell, ht]
      obtain ⟨hp, hl⟩ := cubAG_mem_shell.mp h
      exact ⟨fun i ↦ hp (i + 1), hl⟩
    · rw [← hc m]
      simp only [C, mem_insert, mem_singleton] at hcm ⊢
      rcases hcm with h | h <;> rw [h]
      · exact Or.inl rfl
      · exact Or.inr rfl
  have hfix (m) (hm : m ∈ T) : c m ≠ m := by
    intro heq
    obtain ⟨h, hn⟩ := mem_sdiff.mp hm
    obtain ⟨-, h0, h5⟩ := cubAG_mem_shell.mp h
    have h10 : m 1 = m 0 := congrFun heq 0
    have h21 : m 2 = m 1 := congrFun heq 1
    unfold cubAG_t at h0 h5
    have hcase : m 0 = 6 ∨ m 0 = 5 := by omega
    apply hn
    simp only [C, mem_insert, mem_singleton]
    rcases hcase with hm | hm
    · left; funext i; fin_cases i <;> simp [h21, h10, hm]
    · right; funext i; fin_cases i <;> simp [h21, h10, hm]
  let g (m) := cubAG_beta 15 m * (f m / 3)
  have hg (m) : g (c m) = g m := by
    have hfm : f (c m) = f m := hs m
    simp only [g, cubAG_beta, ht, hfm]
  obtain ⟨k, hk⟩ := three_dvd_sum_of_cycle c hc g hg T hT hfix
  rw [← hsum, ← sum_sdiff hsub]
  have he (m) : cubAG_beta 15 m * f m = 3 * g m := by
    unfold g
    rw [mul_left_comm, Int.mul_ediv_cancel' (hd m)]
  simp_rw [he]
  rw [← mul_sum, hk]
  exact ⟨k, by ring⟩

/-- The two integer logarithmic derivative coefficients in a box. -/
def boxDifference (m : Fin 3 → ℕ) : ℤ :=
  boxLogScaled 15 (isoCount (m 0) (m 1) (m 2)) -
  boxLogScaled 5 (isoCount (m 0) (m 1) (m 2))

private theorem count_cyclic (x y z : ℕ) : isoCount y z x = isoCount x y z := by
  rw [← sortedCount_eq y z x, ← sortedCount_eq x y z]
  simp only [sortedCount]
  congr 1 <;> omega

theorem boxDifference_cyclic (m : Fin 3 → ℕ) :
    boxDifference (fun i ↦ m (i+1)) = boxDifference m := by
  exact congrArg (fun c ↦ boxLogScaled 15 c - boxLogScaled 5 c)
    (count_cyclic (m 0) (m 1) (m 2))

private theorem ghost_on_shell (k : ℕ) (hk : k ≤ 15) :
    ∑ m ∈ cubAG_shell 15, cubAG_beta 15 m *
      boxLogScaled k (isoCount (m 0) (m 1) (m 2)) = 6 * z (2*k) := by
  apply Int.cast_injective (α := ℚ)
  rw [Int.cast_sum, Int.cast_mul, z_cast, coeff, series, ← cubAB_F3_eq,
    cubAG_coeff_F3_shell 15 (by omega)]
  push_cast
  rw [Finset.mul_sum, Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hm : ![m 0, m 1, m 2] = m := by funext i; fin_cases i <;> rfl
  rw [boxLogScaled_eq k _ _ (isoCount_eq _ _ _), hm]
  ring

theorem boxDifference_total :
    ∑ m ∈ cubAG_shell 15, cubAG_beta 15 m * boxDifference m =
      6 * (z 30 - 1650) := by
  simp only [boxDifference, mul_sub, Finset.sum_sub_distrib]
  rw [ghost_on_shell 15 le_rfl, ghost_on_shell 5 (by decide),
    z_table_le_twenty (2*5) (by decide)]
  rfl

/-- The remaining pressure congruence is equivalent to this one finite
comparison of the two cube logarithms. -/
theorem z30_iff_cubes :
    z 30 % 3 = 0 ↔ (boxDifference (fun _ ↦ 6) - boxDifference (fun _ ↦ 5)) % 9 = 0 := by
  have hd (m : Fin 3 → ℕ) : (3 : ℤ) ∣ boxDifference m :=
    dvd_trans (dvd_pow_self _ (Nat.succ_ne_zero _))
      (box_ghost_congruence (m 0) (m 1) (m 2) Nat.prime_three 5 (by decide))
  have h := shell_non_cube boxDifference boxDifference_cyclic hd
  rw [boxDifference_total] at h
  omega

end Turns.Pressure.Degree30
