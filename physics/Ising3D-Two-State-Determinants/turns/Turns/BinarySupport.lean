import Turns.BinarySymbol

/-! Support of powers of the binary transfer matrix on the cubic lattice. -/

namespace Turns.Binary

/-- A step changes parity and increases the Manhattan distance by at most one. -/
theorem add_direction_bound (n : ℕ) (x : Site) (u : ℕ) (hu : u < 6)
    (h : (x 0).natAbs + (x 1).natAbs + (x 2).natAbs ≤ n ∧
      (x 0 + x 1 + x 2) % 2 = (n : ℤ) % 2) :
    ((x + direction u) 0).natAbs + ((x + direction u) 1).natAbs +
        ((x + direction u) 2).natAbs ≤ n + 1 ∧
      ((x + direction u) 0 + (x + direction u) 1 + (x + direction u) 2) % 2 =
        ((n : ℤ) + 1) % 2 := by
  have unit : ∀ v : Fin 6,
      (direction v 0).natAbs + (direction v 1).natAbs + (direction v 2).natAbs = 1 ∧
      (direction v 0 + direction v 1 + direction v 2) % 2 = 1 := by decide +kernel
  specialize unit ⟨u, hu⟩
  dsimp only at unit
  simp only [Pi.add_apply]
  have hx := Int.natAbs_add_le (x 0) (direction u 0)
  have hy := Int.natAbs_add_le (x 1) (direction u 1)
  have hz := Int.natAbs_add_le (x 2) (direction u 2)
  omega

/-- A nonzero coefficient of the `n`th power is supported on the parity class
of `n` in the closed Manhattan ball of radius `n`. -/
theorem support_bound (block : ℕ → ℕ) (n : ℕ) (i j : Fin 12) (x : Site)
    (h : ((symbol block ^ n) i j).coeff x ≠ 0) :
    (x 0).natAbs + (x 1).natAbs + (x 2).natAbs ≤ n ∧
      (x 0 + x 1 + x 2) % 2 = (n : ℤ) % 2 := by
  induction n generalizing j x with
  | zero =>
    rw [pow_zero, Matrix.one_apply] at h
    split at h
    · rw [AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, Finsupp.single_apply] at h
      split at h
      · subst x
        simp
      · contradiction
    · simp at h
  | succ n ih =>
    rw [pow_succ, Matrix.mul_apply, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply] at h
    obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    simp only [symbol, Matrix.of_apply, AddMonoidAlgebra.coeff_mul_single_apply] at hk
    have prev := ih k _ (left_ne_zero_of_mul hk)
    have next := add_direction_bound n _ (k.val / 2) (by omega) prev
    simpa only [neg_add_cancel_right, Nat.cast_succ] using next

end Turns.Binary
