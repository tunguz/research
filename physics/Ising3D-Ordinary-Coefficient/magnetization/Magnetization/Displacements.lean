import Magnetization.Cube

/-!
# Counting displacements in a cube

For each displacement in the cube of radius `R`, construct `(R+1)^3`
distinct ordered pairs in that cube with the given displacement. This
bounds the short-range correlation sum by the variance sum in Appendix A.
-/

namespace Magnetization

open Finset

/-- A nonnegative translation-invariant kernel counts every short
displacement at least `(R+1)^3` times in the double sum. -/
theorem cube_displacements (R : ℕ) (Γ : (Fin 3 → ℤ) → ℝ) (hΓ : ∀ d, 0 ≤ Γ d) :
    (∑ d ∈ cube R, Γ d) * ((R : ℝ) + 1)^3 ≤ ∑ i ∈ cube R, ∑ j ∈ cube R, Γ (i - j) := by
  -- The larger of the two coordinates on each axis is the chosen anchor.
  let e (p : (Fin 3 → ℤ) × (Fin 3 → Fin (R + 1))) : (Fin 3 → ℤ) × (Fin 3 → ℤ) :=
    (fun k => ((p.2 k).val : ℤ) + min (p.1 k) 0,
     fun k => ((p.2 k).val : ℤ) - max (p.1 k) 0)
  have hd : ∀ p, (e p).1 - (e p).2 = p.1 := by
    intro p
    funext k
    simp only [e, Pi.sub_apply]
    omega
  calc
    _ = ∑ p ∈ cube R ×ˢ (univ : Finset (Fin 3 → Fin (R + 1))), Γ p.1 := by
      rw [sum_product, mul_comm]
      simp [mul_sum]
    _ ≤ ∑ p ∈ cube R ×ˢ cube R, Γ (p.1 - p.2) := by
      apply sum_le_sum_of_injOn e
      · intro p _ q _ he
        have heq : p.1 = q.1 := by rw [← hd p, ← hd q, he]
        refine Prod.ext heq ?_
        funext k
        apply Fin.ext
        have hk := congrFun (congrArg Prod.fst he) k
        simp only [e, heq] at hk
        omega
      · intro _ hp
        obtain ⟨p, hsource, rfl⟩ := mem_image.mp hp
        have hp' := cube_mem.mp (mem_product.mp hsource).1
        rw [mem_product, cube_mem, cube_mem]
        constructor <;> intro k <;> have := hp' k <;> simp only [e] <;> omega
      · intro p _
        rw [hd]
      · intro p _ _; exact hΓ _
    _ = _ := by rw [sum_product]

end Magnetization
