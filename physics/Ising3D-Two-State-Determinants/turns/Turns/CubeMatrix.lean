import Turns.CubeSites
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Proper lattice rotations

The action on the four diagonals parametrizes exactly the integral orthogonal
matrices of determinant one. The same matrices act on walk displacements.
-/

namespace Turns.Cube

open Matrix

abbrev Mat₃ := Matrix (Fin 3) (Fin 3) ℤ

private def signed (p : Equiv.Perm (Fin 3)) (s : Fin 3 → ℤˣ) : Mat₃ :=
  (diagonal (fun i => (s i : ℤ))).submatrix p.symm id

private theorem signed_apply (p : Equiv.Perm (Fin 3)) (s : Fin 3 → ℤˣ) (i j : Fin 3) :
    signed p s i j = if i = p j then (s j : ℤ) else 0 := by
  by_cases h : i = p j
  · subst i
    simp [signed]
  · simp [signed, Equiv.symm_apply_eq, h]

private theorem det_signed (p : Equiv.Perm (Fin 3)) (s : Fin 3 → ℤˣ) :
    (signed p s).det = ((p.sign * ∏ i, s i : ℤˣ) : ℤ) := by
  rw [signed, det_permute, det_diagonal, Equiv.Perm.sign_symm,
    Fin.prod_univ_three, Fin.prod_univ_three]
  simp only [Units.val_mul, Int.cast_id]

/-- The standard three-dimensional representation of the cube rotations. -/
def matrix (g : G) : Mat₃ := signed (axes g) (coeff g)

theorem matrix_det (g : G) : (matrix g).det = 1 := by
  rw [matrix, det_signed, coeff_prod, Int.units_mul_self, Units.val_one]

theorem matrix_orthogonal (g : G) : (matrix g)ᵀ * matrix g = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, matrix, signed_apply, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, (axes g).injective.eq_iff, Matrix.one_apply]
  split
  · subst j
    exact congrArg Units.val (Int.units_mul_self (coeff g i))
  · exact mul_zero _

theorem matrix_mulVec (g : G) (v : Walk.Site) : matrix g *ᵥ v = sitePerm g v := by
  funext j
  obtain ⟨i, rfl⟩ := (axes g).surjective j
  rw [sitePerm_apply]
  change (diagonal (fun k => (coeff g k : ℤ)) *ᵥ v) ((axes g).symm (axes g i)) = _
  rw [Equiv.symm_apply_apply, mulVec_diagonal]

theorem matrix_mul (g h : G) : matrix (g * h) = matrix g * matrix h := by
  apply mulVec_injective
  funext x
  rw [← mulVec_mulVec, matrix_mulVec, matrix_mulVec, matrix_mulVec, sitePerm_mul]

theorem matrix_injective : Function.Injective matrix := by
  intro g h he
  have e (i : Fin 3) : (coeff g i : ℤ) =
      if axes g i = axes h i then (coeff h i : ℤ) else 0 := by
    simpa only [matrix, signed_apply, ite_true] using
      congrArg (fun M : Mat₃ => M (axes g i) i) he
  have hp (i : Fin 3) : axes g i = axes h i := by
    by_contra hn
    exact (coeff g i).ne_zero ((e i).trans (ite_eq_right hn))
  apply rotation_ext (Equiv.Perm.ext hp)
  funext i
  exact Units.ext ((e i).trans (ite_eq_left (hp i)))

/-- A length-one integer column has just one nonzero entry, a unit. -/
private theorem unit_column (x : Fin 3 → ℤ) (h : ∑ i, x i * x i = 1) :
    ∃ (j : Fin 3) (s : ℤˣ), ∀ i, x i = if i = j then (s : ℤ) else 0 := by
  obtain ⟨j, hj, hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero (ne_of_eq_of_ne h one_ne_zero)
  have he := (Finset.sum_erase_add Finset.univ (fun i => x i * x i) hj).trans h
  have hrest : 0 ≤ ∑ i ∈ Finset.univ.erase j, x i * x i :=
    Finset.sum_nonneg (fun i _ => mul_self_nonneg _)
  have hj' : x j * x j = 1 := by
    have := mul_self_nonneg (x j)
    omega
  refine ⟨j, ⟨x j, x j, hj', hj'⟩, ?_⟩
  intro i
  by_cases hi : i = j
  · subst i
    rw [ite_eq_left rfl]
  rw [ite_eq_right hi]
  have hz : ∑ i ∈ Finset.univ.erase j, x i * x i = 0 := by omega
  exact mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => mul_self_nonneg (x i))).mp hz i (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩))

private theorem orthogonal_signed (M : Mat₃) (ho : Mᵀ * M = 1) :
    ∃ (p : Equiv.Perm (Fin 3)) (s : Fin 3 → ℤˣ), M = signed p s := by
  have he (j k : Fin 3) : ∑ i, M i j * M i k = if j = k then 1 else 0 := by
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using
      congrArg (fun N : Mat₃ => N j k) ho
  choose f s hs using fun j => unit_column (fun i => M i j)
    ((he j j).trans (ite_eq_left rfl))
  have hf : Function.Injective f := by
    intro j k ejk
    by_contra hne
    have h := he j k
    simp only [hs, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true, ejk, ite_eq_right hne] at h
    exact mul_ne_zero (s j).ne_zero (s k).ne_zero h
  refine ⟨Equiv.ofBijective f hf.bijective_of_finite, s, ?_⟩
  ext i j
  rw [signed_apply]
  exact hs _ _

/-- An integral matrix is a proper lattice rotation exactly when it is obtained
from a unique permutation of the four body diagonals. -/
theorem matrix_iff (M : Mat₃) :
    Mᵀ * M = 1 ∧ M.det = 1 ↔ ∃! g : G, matrix g = M := by
  constructor
  · rintro ⟨ho, hd⟩
    obtain ⟨p, s, rfl⟩ := orthogonal_signed M ho
    rw [det_signed] at hd
    have ha : p.sign * ∏ i, s i = 1 := Units.ext hd
    have hp : ∏ i, s i = p.sign :=
      mul_left_cancel (ha.trans (Int.units_mul_self p.sign).symm)
    obtain ⟨g, ⟨hg, hs⟩, _⟩ := proper_existsUnique p s hp
    have he : matrix g = signed p s := by rw [matrix, hg, hs]
    exact ⟨g, he, fun _ h => matrix_injective (h.trans he.symm)⟩
  · rintro ⟨g, rfl, _⟩
    exact ⟨matrix_orthogonal g, matrix_det g⟩

/-- The integral matrix acts on the six walk directions by the ray permutation. -/
theorem matrix_step (g : G) (u : Ray) :
    matrix g *ᵥ Walk.step u = Walk.step (rotate g u) := by
  rw [matrix_mulVec, ← step_rayPerm, rayPerm_apply]

end Turns.Cube
