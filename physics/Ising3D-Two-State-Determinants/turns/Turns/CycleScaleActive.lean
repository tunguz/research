import Turns.CycleScaleSwap
import Turns.CycleScaleNorm
import Turns.CycleTransformDefs

/-!
# Normalizing a unique active straight label

Use the inverse of the corresponding diagonal entry of A minus C.
Its reduction is a unit, so the adjusted scale stays small. The
off-diagonal entries remain equal and nonzero at this step.
-/

namespace Turns.CycleScale

open Walk CyclicDescent

theorem model_active {L : Type*} [Field L] (p : Fin 7 → L) (m : L)
    (hm : m * (p 0 - p 2) = 1) :
    model (fun j => m * p j) =
      CycleSeries.rule (m * (p 1 - p 3)) (m * p 2) (m * p 4)
        (m * p 6) (m * p 6) (m * p 3) (m * p 5) := by
  have h0 : 1 + m * p 2 = m * p 0 := by linear_combination -hm
  have h1 : m * (p 1 - p 3) + m * p 3 = m * p 1 := by ring
  rw [CycleSeries.rule, h0, h1]
  rfl

theorem first_active {q : ℚ} {s : O} {p : Fin 7 → O}
    (hs : s ≠ 0) (hp : ¬ IsUnit s) (hu : IsUnit (p 0))
    (hsmall : ∀ j : Fin 7, j ≠ 0 → ρ (p j) = 0) (hn : p 6 ≠ 0)
    (hm : ∀ n : ℕ, 0 < n → ι (moment (model p) n) =
      6 * algebraMap ℚ F (-2 / q) * Pressure.z n * ι s ^ n) :
    ∃ s δ a b u c d : F, ‖s‖ < 1 ∧ ‖δ‖ < 1 ∧ ‖a‖ < 1 ∧ ‖b‖ < 1 ∧
      ‖u‖ < 1 ∧ ‖c‖ < 1 ∧ ‖d‖ < 1 ∧ s ≠ 0 ∧ u ≠ 0 ∧ a ^ 2 + c ^ 2 = 0 ∧
      ∀ n : ℕ, 0 < n → moment (CycleSeries.rule δ a b u u c d) n =
        6 * algebraMap ℚ F (-2 / q) * Pressure.z n * s ^ n := by
  have hun : IsUnit (p 0 - p 2) := by
    rw [← rho_unit, map_sub, hsmall 2 (by decide), sub_zero, rho_unit]
    exact hu
  let y := ι ∘ p
  let m := (ι (p 0 - p 2))⁻¹
  have he : ι (p 0 - p 2) ≠ 0 := (map_ne_zero_iff _ hi).mpr hun.ne_zero
  have hm0 : m ≠ 0 := inv_ne_zero he
  have h1 : m * (y 0 - y 2) = 1 := by
    dsimp only [y, Function.comp_apply]
    rw [← map_sub, inv_mul_cancel₀ he]
  have hlt (z : O) (hz : ρ z = 0) : ‖m * ι z‖ < 1 := by
    rw [norm_mul, show ‖m‖ = 1 by rw [show m = (ι (p 0 - p 2))⁻¹ from rfl, norm_inv,
      (norm_unit _).mpr hun, inv_one], one_mul, norm_small]
    exact hz
  refine ⟨m * ι s, m * (y 1 - y 3), m * y 2, m * y 4, m * y 6, m * y 3, m * y 5,
    hlt _ ((rho_zero _).mpr hp), ?_, hlt _ (hsmall _ (by decide)), hlt _ (hsmall _ (by decide)),
    hlt _ (hsmall _ (by decide)), hlt _ (hsmall _ (by decide)), hlt _ (hsmall _ (by decide)),
    mul_ne_zero hm0 ((map_ne_zero_iff _ hi).mpr hs),
    mul_ne_zero hm0 ((map_ne_zero_iff _ hi).mpr hn), ?_, ?_⟩
  · dsimp only [y, Function.comp_apply]
    rw [← map_sub]
    apply hlt
    rw [map_sub, hsmall _ (by decide), hsmall _ (by decide), sub_zero]
  · dsimp only [y, Function.comp_apply]
    rw [mul_pow, mul_pow, ← mul_add, ← map_pow, ← map_pow, ← map_add, scaled_reversal hm,
      map_zero, mul_zero]
  · intro n hn'
    have ht := hm n hn'
    rw [map_moment, model_map] at ht
    rw [← model_active y m h1, ← model_scale, Rational.moment_scale]
    change m ^ n * moment (model (ι ∘ p)) n = _
    rw [ht, mul_pow]
    ac_rfl

end Turns.CycleScale
