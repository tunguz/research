import EvansIndices
import EvansSigns

/-! Enclose the five exact gauge directions in the endpoint integer boxes.
Only the entries linear in w require a bound on the square root. The
sole quadratic entry occurs in a dropped row.
-/
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 4096
noncomputable section
namespace PC3461.Evans

private theorem freq_box (σ a b : ℝ) (hs : 0 ≤ σ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hl : a^2 ≤ σ^2 / (19/14)) (hu : σ^2 / (19/14) ≤ b^2) :
    a ≤ w σ ∧ w σ ≤ b := by
  have hw : 0 ≤ w σ := div_nonneg hs (Real.sqrt_nonneg _)
  have hsquare : (w σ)^2 = σ^2 / (19/14) := by
    rw [w, div_pow, Real.sq_sqrt (by norm_num)]
  rw [← sq_le_sq₀ ha hw, ← sq_le_sq₀ hw hb, hsquare]
  exact ⟨hl, hu⟩

theorem w_lower :
    242084719576797398107370307859260454573724127535 / 10^50 ≤ w lo ∧
      w lo ≤ 242084719576797398107370307859260454573724127536 / 10^50 := by
  apply freq_box <;> norm_num [lo]

theorem w_upper :
    242084719576797399824160458417164715218541799924 / 10^50 ≤ w hi ∧
      w hi ≤ 242084719576797399824160458417164715218541799925 / 10^50 := by
  apply freq_box <;> norm_num [hi]

private theorem retained :
    retain = ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 13, 14, 16, 17, 18] := by
  funext i
  fin_cases i <;> rfl

private theorem offset :
    (Fin.natAdd 10 : Fin 5 → Fin 15) = ![10, 11, 12, 13, 14] := by
  funext i
  fin_cases i <;> rfl

theorem gauge_lower : ∀ (i : Ix) (j : Fin 5),
    |10^40 * Junction.gauge (w lo) (retain i) j - (boxLo i (Fin.natAdd 10 j) : ℝ)| ≤ 2 := by
  intro i j
  rw [retained, offset, abs_le]
  fin_cases i <;> fin_cases j <;> norm_num [Junction.gauge, boxLo] <;>
    constructor <;> linarith only [w_lower.1, w_lower.2]

theorem gauge_upper : ∀ (i : Ix) (j : Fin 5),
    |10^40 * Junction.gauge (w hi) (retain i) j - (boxHi i (Fin.natAdd 10 j) : ℝ)| ≤ 2 := by
  intro i j
  rw [retained, offset, abs_le]
  fin_cases i <;> fin_cases j <;> norm_num [Junction.gauge, boxHi] <;>
    constructor <;> linarith only [w_upper.1, w_upper.2]

#print axioms w_lower
#print axioms w_upper
#print axioms gauge_lower
#print axioms gauge_upper
end PC3461.Evans
end
