import Turns.BinaryDecode
import Turns.BinaryEntries
import Turns.BinaryPacked

/-!
# Exact coefficient matrices at the two binary witnesses

The tables in `BinaryData` are verified against the Laurent coefficient
formula entry by entry. The final determinant and rank statements use only
the block assignments, displacement vectors, and indicated column choices.
-/

namespace Turns.Binary

private lemma isolates74 : Isolates 38 1444 74 := by
  intro x y z h he
  exact (Packed.packed_origin h he).mp

private lemma isolates148 : Isolates 2776 2849 148 := by
  intro x y z h he
  exact (Packed.packed_origin148 h he).mp

private theorem decoded_entry {b c N : ℕ} (hb : 1 ≤ b) (hc : b ≤ c) (h : Isolates b c N)
    (block : ℕ → ℕ) (i : ℕ) (j : Fin 96) (hi : 2 * i + 4 ≤ N) :
    (if Packed.derivative b c block (2 * Packed.dest (j.val / 4) + j.val % 2)
      (2 * i + 4) (j.val / 16) (j.val / 2 % 2) then (1 : ZMod 2) else 0) =
      entry block i j := by
  exact derivative_coeff hb hc h block
    ⟨2 * Packed.dest (j.val / 4) + j.val % 2, by unfold Packed.dest; split <;> omega⟩
    i (j.val / 16) (j.val / 2 % 2) (by omega) (by omega) hi

theorem table74_apply (i : Fin 36) (j : Fin 48) : table74 i j = D74 i j := by
  change bit (rows74.get i) j.val = entry _ _ _
  rw [bit, Packed.rows_eq74,
    ← decoded_entry (by decide) (by decide) isolates74 _ _ _ (by omega)]
  have eqs : ∀ j : Fin 48, (evenColumn j).val / 4 = j.val / 2 ∧
      (evenColumn j).val % 2 = 0 ∧ (evenColumn j).val / 16 = j.val / 8 ∧
      (evenColumn j).val / 2 % 2 = j.val % 2 := by decide +kernel
  obtain ⟨h₁, h₂, h₃, h₄⟩ := eqs j
  rw [h₁, h₂, h₃, h₄, add_zero]

theorem table148_apply (i : Fin 73) (j : Fin 96) : table148 i j = D148 i j := by
  change bit (rows148.get i) j.val = entry _ _ _
  rw [bit, Packed.rows_eq148]
  exact decoded_entry (by decide) (by decide) isolates148 _ _ _ (by omega)

theorem coeff_det74 : ((Matrix.of D74).submatrix id column74).det ≠ 0 := by
  rw [show Matrix.of D74 = table74 from Matrix.ext fun i j => (table74_apply i j).symm]
  exact det74

theorem coeff_det148 : ((Matrix.of D148).submatrix id column148).det ≠ 0 := by
  rw [show Matrix.of D148 = table148 from Matrix.ext fun i j => (table148_apply i j).symm]
  exact det148

theorem coeff_rank74 : (Matrix.of D74).rank = 36 := by
  rw [show Matrix.of D74 = table74 from Matrix.ext fun i j => (table74_apply i j).symm]
  exact rank74

/-- Adding the other internal column of each turn preserves full row rank. -/
theorem coeff_rank74_full :
    (Matrix.of fun (i : Fin 36) (j : Fin 96) => entry Packed.block74 i.val j).rank = 36 := by
  let A := Matrix.of fun (i : Fin 36) (j : Fin 96) => entry Packed.block74 i.val j
  have h := Matrix.rank_submatrix_le A id evenColumn
  change (Matrix.of D74).rank ≤ A.rank at h
  rw [coeff_rank74] at h
  exact le_antisymm (by simpa using Matrix.rank_le_card_height A) h

theorem coeff_rank148 : (Matrix.of D148).rank = 73 := by
  rw [show Matrix.of D148 = table148 from Matrix.ext fun i j => (table148_apply i j).symm]
  exact rank148

end Turns.Binary
