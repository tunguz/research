import Turns.ReversalPolesInputs
import Turns.ScalarBridge

/-!
# The scalar endpoint without reversals

Undo the common walk scale before specializing all the moment equations
simultaneously. A specialization that preserves zero entries and equal
entries suffices to retain the two diagonal layers.
-/

namespace Turns.Reversal.Poles
open Walk

variable {K : Type*} [Field K] [CharZero K]

theorem Rows.unscale {Q : ℚ} {s : K} {A B D : Mat K}
    (h : Rows Q s A B D) (hq : Q ≠ 0) (hs : s ≠ 0) :
    Matches Pressure.coeff (-2 / (Q : K))
      (mapBlocks (s⁻¹ * ·) (ruleOf A B D)) := by
  intro n
  have hn : (Q : K) ≠ 0 := Rat.cast_ne_zero.mpr hq
  rw [Rational.moment_scale, h _ (by omega), ← Nat.cast_succ, ← Pressure.V_cast,
    map_intCast, Pressure.V, Int.cast_mul, Int.cast_ofNat, inv_pow]
  field_simp
  ring

/-- The scalar calculation over ℂ rules out this endpoint over any
characteristic-zero field, including the completed algebraic closure at three. -/
theorem no_scalar_rows {Q : ℚ} {s a b y : K} (hq : Q ≠ 0) (hs : s ≠ 0)
    (h : Rows Q s !![a,0;0,b] !![0,0;0,y] 0) : False := by
  obtain ⟨L, _, φ, hr, hm⟩ := (h.unscale hq hs).specialize
  have h0 : φ 0 = 0 := by simpa using hr 0
  let ψ := (IsAlgClosed.lift : AlgebraicClosure ℚ →ₐ[ℚ] ℂ).comp L.val
  let f (x : K) := ψ (φ (s⁻¹ * x))
  have he : mapBlocks ψ (mapBlocks φ (mapBlocks (s⁻¹ * ·)
      (ruleOf !![a,0;0,b] !![0,0;0,y] 0))) =
      Scalar.diagonalRule (f a) (f b) 0 (f y) := by
    funext u v
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [ruleOf, Scalar.diagonalRule, mapBlocks, rule, Matrix.map_apply] <;>
      split_ifs <;> simp [f,h0]
  have hc := hm.map ψ
  rw [he] at hc
  exact Scalar.no_identity _ _ _ _ ((identity_iff _ _).mpr hc)

end Turns.Reversal.Poles
