import Turns.WalkTrace

/-! # Walks grouped by their endpoint rays -/

noncomputable section

namespace Turns.Walk

variable {R : Type*} [CommRing R]

/-- The matrix of walk weights with fixed endpoint rays and displacement. -/
def walkBlock (T : Blocks R) (n : ℕ) (u v : Ray) (p : Site) : Mat R :=
  Matrix.of fun i j => walks T n (u, i) (v, j) p

theorem walkBlock_zero (T : Blocks R) (u v : Ray) (p : Site) :
    walkBlock T 0 u v p = if u = v ∧ p = 0 then 1 else 0 := by
  ext i j
  by_cases h : u = v <;> by_cases hp : p = 0 <;>
    simp [walkBlock, walks, Matrix.one_apply, h, hp]

theorem walkBlock_succ (T : Blocks R) (n : ℕ) (u v : Ray) (p : Site) :
    walkBlock T (n + 1) u v p =
      ∑ w : Ray, T u w * walkBlock T n w v (-step u + p) := by
  ext i j
  rw [Matrix.sum_apply]
  simp only [walkBlock, Matrix.of_apply, walks, Matrix.mul_apply, Fintype.sum_prod_type]

end Turns.Walk
