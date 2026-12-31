import Turns.BinaryGaugeBase
import Turns.UnitDeriv

/-! # Derivatives of the pressure coefficients for independent turns -/

noncomputable section
namespace Turns.Binary.Gauge

open MvPolynomial

/-- The coefficient of degree `n + 1` at fixed multiplier `1/4`. -/
def pressure (K : Type*) [Field K] (n : ℕ) : MvPolynomial (Fin 96) K :=
  C (-1 / (4 * (n + 1 : K))) * Walk.moment (Unit.blocks X) (n + 1)

private theorem map_T (K : Type*) [Field K] :
    Walk.mapBlocks (MvPolynomial.map (Int.castRingHom K)) Unit.T = Unit.blocks X := by
  funext u v
  ext r s
  simp only [Walk.mapBlocks, Matrix.map_apply, Unit.T, Unit.blocks, Walk.rule]
  split_ifs <;> simp [Matrix.one_apply]

/-- Cyclicity supplies `n + 1` equal terms, cancelling the denominator
in the logarithmic coefficient and leaving the return weight. -/
theorem eval_pderiv_pressure {K : Type*} [Field K] [CharZero K]
    (x : Fin 96 → K) (n : ℕ) (j : Fin 96) :
    eval x (pderiv j (pressure K n)) = (-1 / 4 : K) * ret x n j := by
  have hn : (n : K) + 1 ≠ 0 := by
    rw [← Nat.cast_succ, Nat.cast_ne_zero]
    exact Nat.succ_ne_zero _
  rw [pressure, pderiv_C_mul, map_mul, eval_C, ← map_T K, ← Walk.map_moment,
    pderiv_map, Walk.pderiv_moment Unit.T j (Unit.a j) (Unit.b j) (Unit.pderiv_T j),
    map_mul, map_add, map_natCast, map_one, map_mul, map_add, map_natCast, map_one,
    ← mul_assoc, div_mul_eq_div_div, div_mul_cancel₀ _ hn, Walk.walks_eq, eval_map]
  change _ * aeval x _ = _
  rw [Walk.map_walks, Unit.aeval_T, ret, Walk.walks_eq]

end Turns.Binary.Gauge
