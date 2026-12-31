import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Ring.Defs

namespace Turns.Unit

/-- Restrict the convolution to even degrees starting with degree four. -/
theorem even_convolution {R : Type*} [CommRing R] {n : ℕ} (i : Fin n)
    (u d : ℕ → R) (ho : ∀ k, k % 2 = 1 → u k = 0) (hd : d 2 = 0) :
    ∑ k ∈ Finset.range (2 * i.val + 4), d (k + 1) * u (2 * i.val + 3 - k) =
      ∑ k : Fin n, (if k ≤ i then u (2 * (i.val - k.val)) else 0) * d (2 * k.val + 4) := by
  have le_of_ne (k : Fin n)
      (h : (if k ≤ i then u (2 * (i.val - k.val)) else 0) * d (2 * k.val + 4) ≠ 0) : k ≤ i := by
    by_contra hn
    simp [hn] at h
  symm
  refine Finset.sum_bij_ne_zero (fun k _ _ => 2 * k.val + 3) ?_ ?_ ?_ ?_
  · intro k _ hk
    have := le_of_ne k hk
    exact Finset.mem_range.mpr (by omega)
  · intro k _ _ l _ _ h
    omega
  · intro k hk h
    have hlt := Finset.mem_range.mp hk
    have h₁ : k ≠ 1 := fun e => h (by rw [e, hd, zero_mul])
    have h₂ : (2 * i.val + 3 - k) % 2 ≠ 1 := fun e => h (by rw [ho _ e, mul_zero])
    let j : Fin n := ⟨(k - 3) / 2, by omega⟩
    have e : 2 * j.val + 3 = k := by dsimp [j]; omega
    refine ⟨j, Finset.mem_univ _, ?_, e⟩
    rw [ite_eq_left (show j ≤ i by omega), show 2 * j.val + 4 = k + 1 by omega,
      show 2 * (i.val - j.val) = 2 * i.val + 3 - k by omega, mul_comm]
    exact h
  · intro k _ hk
    have hki := le_of_ne k hk
    rw [ite_eq_left hki, show 2 * i.val + 3 - (2 * k.val + 3) = 2 * (i.val - k.val) by omega, mul_comm]

end Turns.Unit
