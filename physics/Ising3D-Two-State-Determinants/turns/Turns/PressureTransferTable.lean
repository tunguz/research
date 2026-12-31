import Turns.PressureTransferModel

/-!
# Splitting the finite transfer computation

Large cross-sections are checked individually. All remaining entries run
through the same integer recurrence as part of the final shell sum.
-/

namespace Turns.Pressure

/-- A table on already sorted sides. -/
def tableSum (n : ℕ) (f : ℕ → ℕ → ℕ → ℤ) : ℤ :=
  shellSum n fun L W Z ↦
    let a := max L W
    let b := min L W
    let c := max b Z
    f (max a c) (min a c) (min b Z)

theorem transfer_table (n : ℕ) (f : ℕ → ℕ → ℕ → ℤ)
    (h : ∀ x y z : ℕ, f x y z = boxLogScaled n (isoCount x y z)) :
    transfer n = tableSum n f := by
  unfold tableSum
  simp_rw [h]
  rfl

end Turns.Pressure
