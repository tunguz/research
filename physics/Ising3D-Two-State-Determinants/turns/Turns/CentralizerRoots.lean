import Turns.CentralizerAxis

/-! # Square roots of a nontrivial projective involution -/

noncomputable section

namespace Turns.Centralizer

open Matrix
open scoped MatrixGroups

/-- The diagonal torus has exactly one nontrivial projective involution. -/
theorem diagonal_projective_involution {X : GL₂}
    (hd : (X : Mat) 0 1 = 0) (he : (X : Mat) 1 0 = 0)
    (hs : ProjGenLinGroup.mk X * ProjGenLinGroup.mk X = 1) :
    ProjGenLinGroup.mk X = 1 ∨ ProjGenLinGroup.mk X = ProjGenLinGroup.mk (pauli 2) := by
  by_cases hn : ProjGenLinGroup.mk X = 1
  · exact .inl hn
  refine .inr (diagonal_involution hn hs (.inl ⟨(X : Mat) 0 0, (X : Mat) 1 1, ?_⟩))
  ext i j
  fin_cases i <;> fin_cases j <;> simp [D, hd, he]

/-- A lift of a square root commutes with the diagonal lift of the
involution, since it commutes with its own square. -/
private theorem root_diagonal {X : GL₂}
    (hx : ProjGenLinGroup.mk X * ProjGenLinGroup.mk X = ProjGenLinGroup.mk (pauli 2)) :
    ∃ a b : ℂ, (X : Mat) = D a b := by
  rw [← map_mul] at hx
  obtain ⟨c, hc, he⟩ := mk_iff.mp hx
  change (X : Mat) * (X : Mat) = c • D (-Complex.I) Complex.I at he
  apply commutes_D (neg_ne_self.mpr Complex.I_ne_zero)
  apply smul_right_injective Mat hc
  dsimp only
  rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← he, mul_assoc]

private theorem diagonal_roots {x y : PGL(2, ℂ)}
    (hs : ProjGenLinGroup.mk (pauli 2) * ProjGenLinGroup.mk (pauli 2) = 1)
    (hx : x * x = ProjGenLinGroup.mk (pauli 2))
    (hy : y * y = ProjGenLinGroup.mk (pauli 2)) :
    x = y ∨ x = y⁻¹ := by
  obtain ⟨X, rfl⟩ := ProjGenLinGroup.mk_surjective x
  obtain ⟨Y, rfl⟩ := ProjGenLinGroup.mk_surjective y
  obtain ⟨a, b, hX⟩ := root_diagonal hx
  obtain ⟨c, d, hY⟩ := root_diagonal hy
  have hc : Y * X = X * Y := by
    apply Units.ext
    rw [Units.val_mul, Units.val_mul, hX, hY]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [D, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
  have he : ProjGenLinGroup.mk (X * Y) * ProjGenLinGroup.mk (X * Y) = 1 := by
    rw [← map_mul, mul_assoc, ← mul_assoc Y, hc, ← mul_assoc, ← mul_assoc,
      mul_assoc (X * X), map_mul, map_mul, map_mul, hx, hy, hs]
  have hd : (↑(X * Y) : Mat) 0 1 = 0 := by
    simp [hX, hY, D, Matrix.mul_apply, Fin.sum_univ_two]
  have hf : (↑(X * Y) : Mat) 1 0 = 0 := by
    simp [hX, hY, D, Matrix.mul_apply, Fin.sum_univ_two]
  rcases diagonal_projective_involution hd hf he with h | h
  · exact .inr (eq_inv_iff_mul_eq_one.mpr (by rwa [← map_mul]))
  · exact .inl (mul_right_cancel ((map_mul _ _ _).symm.trans (h.trans hy.symm)))

/-- Two projective square roots of the same nonidentity involution
are equal or inverse to each other. -/
theorem projective_roots {a x y : PGL(2, ℂ)} (ha : a ≠ 1) (ha2 : a * a = 1)
    (hx : x * x = a) (hy : y * y = a) : x = y ∨ x = y⁻¹ := by
  obtain ⟨P, hP⟩ := first_axis ha ha2
  let f := MulAut.conj (ProjGenLinGroup.mk P⁻¹)
  have he : f a = ProjGenLinGroup.mk (pauli 2) := by
    unfold f
    rw [MulAut.conj_apply, ← map_inv, inv_inv]
    exact hP
  have hs : f a * f a = 1 := by rw [← map_mul, ha2, map_one]
  rw [he] at hs
  rcases diagonal_roots (x := f x) (y := f y) hs (by rw [← map_mul, hx, he])
      (by rw [← map_mul, hy, he]) with h | h
  · exact .inl (f.injective h)
  · exact .inr (f.injective (by rwa [map_inv]))

end Turns.Centralizer
