import Ising.PaperII.Cubic.Coefficients.Shell
import Ising.Shared.Lattice.Coefficients.CoeffModel

/-!
# An integer sum over box sizes for the cubic pressure

The indices in the list calculation count steps. The box coefficients take
lengths in sites. Only evaluate a box when its weight belongs to the shell.
-/

namespace Turns.Pressure

open Ising3D Finset

/-- The six alternating binomial weights of the finite shell. -/
def shellSum (n : ℕ) (g : ℕ → ℕ → ℕ → ℤ) : ℤ :=
  ((List.range (n + 1)).flatMap fun i ↦ (List.range (n + 1)).flatMap fun j ↦
    (List.range (n + 1)).map fun k ↦
      if i + j + k ≤ n ∧ n - (i + j + k) ≤ 5 then
        (-1 : ℤ) ^ (n - (i + j + k)) * (Nat.choose 5 (n - (i + j + k)) : ℤ) *
          g (i + 1) (j + 1) (k + 1)
      else 0).sum

private theorem shellSum_eq (n : ℕ) (g : ℕ → ℕ → ℕ → ℤ) :
    shellSum n g = ∑ m ∈ cubAG_shell n, cubAG_beta n m * g (m 0) (m 1) (m 2) := by
  let s := range (n + 1) ×ˢ range (n + 1) ×ˢ range (n + 1)
  let t (p : ℕ × ℕ × ℕ) := p.1 + p.2.1 + p.2.2
  let boxOf (p : ℕ × ℕ × ℕ) := ![p.1 + 1, p.2.1 + 1, p.2.2 + 1]
  have ht (p : ℕ × ℕ × ℕ) : cubAG_t n (boxOf p) = (n : ℤ) - t p := by
    simp [cubAG_t, boxOf, t]
    ring
  trans ∑ p ∈ s.filter (fun p ↦ t p ≤ n ∧ n - t p ≤ 5),
    (-1 : ℤ) ^ (n - t p) * (Nat.choose 5 (n - t p) : ℤ) *
      g (p.1 + 1) (p.2.1 + 1) (p.2.2 + 1)
  · rw [shellSum, list_sum_flatMap_range_three, sum_filter]
    simp only [s, sum_product, t]
  · refine sum_bij (fun p _ ↦ boxOf p) ?_ ?_ ?_ ?_
    · intro p hp
      rw [cubAG_mem_shell, ht]
      have h := (mem_filter.mp hp).2
      exact ⟨fun i ↦ by fin_cases i <;> simp [boxOf], by omega, by omega⟩
    · intro p _ q _ heq
      exact Prod.ext (Nat.succ.inj (congrFun heq 0))
        (Prod.ext (Nat.succ.inj (congrFun heq 1)) (Nat.succ.inj (congrFun heq 2)))
    · intro m hm
      obtain ⟨h, h₁, h₂⟩ := cubAG_mem_shell.mp hm
      have h0 := h 0
      have h1 := h 1
      have h2 := h 2
      unfold cubAG_t at h₁ h₂
      refine ⟨(m 0 - 1, m 1 - 1, m 2 - 1), ?_, ?_⟩
      · simp only [mem_filter, s, mem_product, mem_range, t]
        omega
      · funext i
        fin_cases i <;> simp [boxOf, Nat.sub_add_cancel h0, Nat.sub_add_cancel h1,
          Nat.sub_add_cancel h2]
    · intro p _
      rw [cubAG_beta, ht, show ((n : ℤ) - t p).toNat = n - t p by omega]
      rfl

/-- Entries outside the finite region of relevant boxes do not affect the sum. -/
theorem shellSum_congr {n : ℕ} {g g' : ℕ → ℕ → ℕ → ℤ}
    (h : ∀ L W Z : ℕ, 0 < L → 0 < W → 0 < Z → L + W + Z ≤ n + 3 →
      g L W Z = g' L W Z) : shellSum n g = shellSum n g' := by
  rw [shellSum_eq, shellSum_eq]
  refine sum_congr rfl fun m hm ↦ ?_
  obtain ⟨hpos, ht, -⟩ := cubAG_mem_shell.mp hm
  unfold cubAG_t at ht
  rw [h _ _ _ (hpos 0) (hpos 1) (hpos 2) (by omega)]

/-- If the supplied box table gives the scaled logarithmic coefficients, the
integer shell sum gives the same scaled coefficient of the limiting pressure. -/
theorem shell_coeff (n : ℕ) (_hn : 0 < n) (g : ℕ → ℕ → ℕ → ℤ)
    (hg : ∀ L W Z : ℕ, (g L W Z : ℚ) =
      (n : ℚ) * PowerSeries.coeff (2 * n) (cubAG_logP ![L, W, Z])) :
    (n : ℚ) * PowerSeries.coeff (2 * n) cubAB_F3 = (shellSum n g : ℚ) := by
  rw [cubAG_coeff_F3_shell n (by omega), shellSum_eq, Int.cast_sum, mul_sum]
  refine sum_congr rfl fun m _ ↦ ?_
  have hm : ![m 0, m 1, m 2] = m := by funext i; fin_cases i <;> rfl
  rw [Int.cast_mul, hg, hm, mul_left_comm]

end Turns.Pressure
