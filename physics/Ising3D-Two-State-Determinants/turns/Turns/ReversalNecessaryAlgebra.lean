import Turns.ReversalNecessaryLocal
import Mathlib.LinearAlgebra.Matrix.Nondegenerate

/-! # Irreducibility of the straight and reversal pair -/

namespace Turns.Reversal.Poles
open Walk Matrix

variable {K : Type*} [Field K] {A D : Mat K}

/-- Neither block preserves an eigenline of the other. -/
theorem Necessary.no_eigenline (h : Necessary A D) {v : Fin 2 → K} {a d : K}
    (ha : A *ᵥ v = a • v) (hd : D *ᵥ v = d • v) : v = 0 := by
  apply eq_zero_of_mulVec_eq_zero h.comm
  rw [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hd, ha, mulVec_smul, mulVec_smul,
    ha, hd, smul_comm, sub_self]

/-- The same conclusion holds for row vectors. -/
theorem Necessary.no_left_eigenline (h : Necessary A D) {v : Fin 2 → K} {a d : K}
    (ha : v ᵥ* A = a • v) (hd : v ᵥ* D = d • v) : v = 0 := by
  apply eq_zero_of_vecMul_eq_zero h.comm
  rw [vecMul_sub, ← vecMul_vecMul, ← vecMul_vecMul, ha, hd, smul_vecMul, smul_vecMul,
    hd, ha, smul_comm, sub_self]

end Turns.Reversal.Poles
