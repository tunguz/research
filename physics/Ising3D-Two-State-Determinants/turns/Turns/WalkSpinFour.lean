import Turns.WalkSpinRoot
import Turns.WalkSpinSquare

/-! # Degree four of the normalized spinor family -/

noncomputable section

namespace Turns.Walk

private theorem square_shape (v w z : Ray) :
    (-step w + (-step v + (-step (0, true) + 0)) = step z ∧
      rev (0, true) ≠ v ∧ rev v ≠ w ∧ rev w ≠ z) ↔
    (v.1 ≠ 0 ∧ w = (0, false) ∧ z = rev v) := by
  revert v w z
  decide +kernel

variable {R : Type*} [CommRing R]

private theorem four_term (T : Blocks R) (h : ∀ u, T u (rev u) = 0) (v w z : Ray) :
    T (0, true) v * (T v w * (T w z * walkBlock T 1 z (0, true)
      (-step w + (-step v + (-step (0, true) + 0))))) =
      if v.1 ≠ 0 ∧ w = (0, false) ∧ z = rev v then
        Spin.chain T (0, true) (0, true) [v, w, z]
      else 0 := by
  rw [walkBlock_one]
  simp only [← square_shape]
  split
  · rename_i hd
    by_cases h₁ : rev (0, true) = v
    · subst v
      simp [h]
    by_cases h₂ : rev v = w
    · subst w
      simp [h]
    by_cases h₃ : rev w = z
    · subst z
      simp [h]
    rw [ite_eq_left ⟨hd, h₁, h₂, h₃⟩]
    rfl
  · rename_i hd
    simp [hd, -add_zero]

/-- The four squares are the only nonbacktracking four-step returns from
the positive first ray. This reduction does not require rotation covariance. -/
theorem walkBlock_four (T : Blocks R) (h : ∀ u, T u (rev u) = 0) :
    walkBlock T 4 (0, true) (0, true) 0 =
      ∑ v : Ray, if v.1 ≠ 0 then
        Spin.chain T (0, true) (0, true) [v, (0, false), rev v]
      else 0 := by
  rw [walkBlock_succ]
  apply Finset.sum_congr rfl
  intro v _
  rw [walkBlock_succ, Finset.mul_sum]
  simp_rw [walkBlock_succ T 1, Finset.mul_sum, four_term T h]
  by_cases hv : v.1 = 0 <;> simp [hv, ite_and]

end Turns.Walk

namespace Turns.Spin

open Walk (moment walkBlock)

/-- Every orientation of a square has the same trace. -/
private theorem square_trace_eq (a m n d : ℂ) (v : Ray) (hv : v.1 ≠ 0) :
    (chain (reduced a m n d) (0, true) (0, true) [v, (0, false), Walk.rev v]).trace =
      (chain (reduced a m n d) (0, true) (0, true) [(1, true), (0, false), (1, false)]).trace := by
  obtain ⟨g, ⟨hu, hv'⟩, _⟩ := Cube.rotate_existsUnique
    (u := (0, true)) (v := v) (u' := (0, true)) (v' := (1, true)) (Ne.symm hv) (by decide)
  obtain ⟨R, hR⟩ := actsOn_rule a 0 (m + d) n n (d - m) g
  rw [zero_smul] at hR
  have h := hR.intertwine_chain (0, true) (0, true)
    [v, Walk.rev (0, true), Walk.rev v]
  simp only [rule_eq_block, List.map_cons, List.map_nil, Cube.rayPerm_apply, Cube.rotate_rev,
    hu, hv'] at h
  unfold reduced
  change (chain _ _ _ [v, Walk.rev (0, true), Walk.rev v]).trace = _
  rw [← Matrix.trace_units_conj R, h, Units.mul_inv_cancel_right]
  rfl

/-- The first nonzero candidate moment, in exactly the normalization
`S₄ = CT tr((DT)^4) / 12` used in the exclusion equations. -/
theorem reduced_four (a m n d : ℂ) :
    moment (reduced a m n d) 4 / 12 =
      -16 * (m ^ 4 - 6 * m ^ 2 * (n ^ 2 + d ^ 2) + (n ^ 2 + d ^ 2) ^ 2) := by
  have h (u : Ray) : reduced a m n d u (Walk.rev u) = 0 := by
    rcases u with ⟨i, s⟩
    cases s <;> simp [Walk.rev, reduced, block]
  rw [reduced_rooted, Walk.walkBlock_four _ h, Matrix.trace_sum]
  have term (v : Ray) :
      (if v.1 ≠ 0 then
        chain (reduced a m n d) (0, true) (0, true) [v, (0, false), Walk.rev v]
      else (0 : Mat)).trace =
        if v.1 ≠ 0 then
          -8 * (m ^ 4 - 6 * m ^ 2 * (n ^ 2 + d ^ 2) + (n ^ 2 + d ^ 2) ^ 2)
        else 0 := by
    split
    · rename_i hv
      rw [square_trace_eq a m n d v hv, plaquette_trace]
    · exact Matrix.trace_zero _ _
  simp only [term]
  simp [Fintype.sum_prod_type, Fin.sum_univ_three]
  ring

end Turns.Spin
