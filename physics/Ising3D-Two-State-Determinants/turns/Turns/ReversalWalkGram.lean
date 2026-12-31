import Turns.ReversalWalkCoords
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Realizing all nine invariant coordinates

An orthogonal basis diagonalizes any symmetric Gram form, including
degenerate forms. A square root of each diagonal entry therefore realizes
the form by the ordinary dot product on three coordinates. Three traceless
two-by-two matrices identify this dot product with half the trace pairing.
-/

noncomputable section
namespace Turns.Reversal
open Walk Matrix

variable {K : Type*} [Field K] [IsAlgClosed K]

private theorem gram_exists (h₂ : (2 : K) ≠ 0)
    (M : Matrix (Fin 3) (Fin 3) K) (hs : M.IsSymm) :
    ∃ x : Fin 3 → Fin 3 → K, ∀ i j, x i ⬝ᵥ x j = M i j := by
  let _ := invertibleOfNonzero h₂
  let B := M.toBilin'
  have he : ∃ v : Module.Basis (Fin 3) K (Fin 3 → K), B.IsOrthoᵢ v := by
    have hd : Module.finrank K (Fin 3 → K) = 3 := by rw [Module.finrank_pi, Fintype.card_fin]
    let P (n : ℕ) := ∃ v : Module.Basis (Fin n) K (Fin 3 → K), B.IsOrthoᵢ v
    exact Eq.mp (congrArg P hd) (LinearMap.BilinForm.exists_orthogonal_basis (B := B)
        (LinearMap.BilinForm.isSymm_iff.mp (Matrix.isSymm_toBilin'_iff_isSymm.mpr hs)))
  obtain ⟨b,hb⟩ := he
  choose s hs using fun k => IsAlgClosed.exists_pow_nat_eq (B (b k) (b k)) (by decide : 0 < 2)
  let f (v : Fin 3 → K) (k : Fin 3) := b.repr v k * s k
  have hd (u v : Fin 3 → K) : f u ⬝ᵥ f v = B u v := by
    calc
      _ = B (∑ i, b.repr u i • b i) (∑ j, b.repr v j • b j) := by
        rw [LinearMap.map_sum₂]
        apply Finset.sum_congr rfl
        intro i _
        rw [map_sum, Finset.sum_eq_single i]
        · rw [map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, ← hs]
          unfold f
          ring
        · intro j _ hji
          have hz : B (b i) (b j) = 0 := hb hji.symm
          rw [map_smul, map_smul, LinearMap.smul_apply, hz, smul_zero, smul_zero]
        · simp
      _ = B u v := by rw [b.sum_repr, b.sum_repr]
  exact ⟨fun i => f (Pi.single i 1), fun i j => (hd _ _).trans (M.toBilin'_single i j)⟩

variable (δ : K) (hδ : δ ^ 2 = -1)

private def matrixFrom (a : K) (v : Fin 3 → K) : Mat K :=
  !![a / 2 + v 0, v 1 + δ * v 2; v 1 - δ * v 2, a / 2 - v 0]

omit [IsAlgClosed K] in
private theorem matrixFrom_trace (h₂ : (2 : K) ≠ 0) (a : K) (v : Fin 3 → K) :
    (matrixFrom δ a v).trace = a := by
  simp [trace_fin_two, matrixFrom]
  field_simp
  ring

include hδ in
omit [IsAlgClosed K] in
private theorem matrixFrom_det (a : K) (v : Fin 3 → K) :
    (matrixFrom δ a v).det = (a / 2)^2 - v ⬝ᵥ v := by
  simp [det_fin_two, matrixFrom, dotProduct, Fin.sum_univ_three]
  linear_combination (v 2)^2 * hδ

include hδ in
omit [IsAlgClosed K] in
private theorem matrixFrom_pair (h₂ : (2 : K) ≠ 0) (a b : K) (v w : Fin 3 → K) :
    (matrixFrom δ a v * matrixFrom δ b w).trace = a * b / 2 + 2 * (v ⬝ᵥ w) := by
  simp [trace_fin_two, matrixFrom, dotProduct, Fin.sum_univ_three]
  have ht : 2 * (a / 2) * (b / 2) = a * b / 2 := by field_simp
  rw [← ht]
  linear_combination -2 * v 2 * w 2 * hδ

private def gram (v : Fin 9 → K) : Matrix (Fin 3) (Fin 3) K :=
  let x := (v 6 - v 0 * v 1 / 2) / 2
  let y := (v 7 - v 0 * v 2 / 2) / 2
  let z := (v 8 - v 1 * v 2 / 2) / 2
  !![(v 0 / 2)^2 - v 3, x, y;
      x, (v 1 / 2)^2 - v 4, z;
      y, z, (v 2 / 2)^2 - v 5]

/-- Every point of the invariant space has a realization, with no regularity
or irreducibility restriction on the triple. -/
theorem coords_surjective (h₂ : (2 : K) ≠ 0) (v : Fin 9 → K) :
    ∃ A B C : Mat K, coords A B C = v := by
  obtain ⟨δ,hδ⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : K) (by decide : 0 < 2)
  obtain ⟨x,hx⟩ := gram_exists h₂ (gram v) (by
    apply Matrix.IsSymm.ext
    intro i j
    fin_cases i <;> fin_cases j <;> rfl)
  refine ⟨matrixFrom δ (v 0) (x 0), matrixFrom δ (v 1) (x 1), matrixFrom δ (v 2) (x 2), ?_⟩
  funext i
  simp only [coords, matrixFrom_trace δ h₂, matrixFrom_det δ hδ, matrixFrom_pair δ hδ h₂, hx]
  fin_cases i <;> simp [gram] <;> field_simp <;> ring

end Turns.Reversal
