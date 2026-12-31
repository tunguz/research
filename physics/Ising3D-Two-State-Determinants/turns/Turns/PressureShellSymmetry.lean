import Turns.PressureTransferShell
import Ising.Shared.Consequences.Arithmetic.ModRule

/-!
# Rotation of the order-twelve shell

Cyclic permutation of the axes groups the noncubic boxes into triples.
Only the cubes of side four and five can contribute modulo nine when
each individual box term is a multiple of three.
-/

namespace Turns.Pressure

open Ising3D Finset

/-- The contribution of the two fixed boxes to the shell modulo nine. -/
theorem shell_non_cube (f : (Fin 3 → ℕ) → ℤ) (hs : ∀ m, f (fun i ↦ m (i + 1)) = f m)
    (hd : ∀ m, (3 : ℤ) ∣ f m) :
    (9 : ℤ) ∣ (∑ m ∈ cubAG_shell 12, cubAG_beta 12 m * f m) -
      (f (fun _ ↦ 5) - 10 * f (fun _ ↦ 4)) := by
  let c (m : Fin 3 → ℕ) := fun i : Fin 3 ↦ m (i + 1)
  have hc (m) : c (c (c m)) = m := by
    funext i
    fin_cases i <;> rfl
  have ht (m) : cubAG_t 12 (c m) = cubAG_t 12 m := by
    change (12 : ℕ) + (3 : ℤ) - ((m 1 : ℤ) + m 2 + m 0) = _
    rw [cubAG_t]
    ring
  let C : Finset (Fin 3 → ℕ) := {fun _ ↦ 5, fun _ ↦ 4}
  have hsub : C ⊆ cubAG_shell 12 := by
    intro m hm
    simp only [C, mem_insert, mem_singleton] at hm
    rcases hm with rfl | rfl <;> rw [cubAG_mem_shell] <;> decide
  have hsum : (∑ m ∈ C, cubAG_beta 12 m * f m) =
      f (fun _ ↦ 5) - 10 * f (fun _ ↦ 4) := by
    have hne : (fun _ : Fin 3 ↦ (5 : ℕ)) ≠ (fun _ ↦ 4) := by decide
    have h5 : cubAG_beta 12 (fun _ ↦ 5) = 1 := by decide
    have h4 : cubAG_beta 12 (fun _ ↦ 4) = -10 := by decide
    rw [sum_pair hne, h5, h4]
    ring
  let T := cubAG_shell 12 \ C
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
    have hcase : m 0 = 5 ∨ m 0 = 4 := by omega
    apply hn
    simp only [C, mem_insert, mem_singleton]
    rcases hcase with hm | hm
    · left; funext i; fin_cases i <;> simp [h21, h10, hm]
    · right; funext i; fin_cases i <;> simp [h21, h10, hm]
  let g (m) := cubAG_beta 12 m * (f m / 3)
  have hg (m) : g (c m) = g m := by
    have hfm : f (c m) = f m := hs m
    simp only [g, cubAG_beta, ht, hfm]
  obtain ⟨k, hk⟩ := three_dvd_sum_of_cycle c hc g hg T hT hfix
  rw [← hsum, ← sum_sdiff hsub]
  have he (m) : cubAG_beta 12 m * f m = 3 * g m := by
    unfold g
    rw [mul_left_comm, Int.mul_ediv_cancel' (hd m)]
  simp_rw [he]
  rw [← mul_sum, hk]
  exact ⟨k, by ring⟩

end Turns.Pressure
