import Turns.ReversalPolesBridge
import Turns.ReversalPolesFluxBasic
import Turns.ReversalPolesFluxMul
import Turns.ReversalProjectionProjectChart

/-!
# The normalized active scale

The inverse of the active denominator increases the outer index by one
for every shift of the inner Laurent exponent by minus two.
-/

noncomputable section
namespace Turns.Reversal.Straight.Flux.Old
open Infinity.Jet PowerSeries

private theorem scale_inv_aux {R : Type*} [CommRing R] (y : Rˣ) :
    (1 - X * C (y⁻¹).val) * Transform.scale y = 1 := by
  have h : C (y⁻¹).val * C y.val = (1 : PowerSeries R) := by
    rw [← map_mul, Units.inv_mul, map_one]
  have e : (1 - X * C (y⁻¹).val) * (- C y.val) = (Transform.units y).val := by
    rw [Transform.units_val]
    linear_combination X * h
  rw [Transform.scale, ← mul_assoc, e]
  exact (Transform.units y).val_inv

variable (K : Type*) [Field K]

theorem scale_inv :
    (1 - X * C ((x K)⁻¹).val) * Transform.scale (x K) = 1 :=
  scale_inv_aux (x K)

theorem scale : At 0 (Transform.scale (x K)) := by
  have h := scale_inv K
  rw [sub_mul, one_mul, mul_assoc, sub_eq_iff_eq_add] at h
  intro j
  induction j with
  | zero =>
    intro i hi
    rw [h, map_add, coeff_zero_X_mul, add_zero]
    exact At.one 0 i hi
  | succ j ih =>
    intro i hi
    rw [h, map_add, coeff_succ_X_mul, coeff_C_mul, x_inv_val, HahnSeries.coeff_add,
      At.one _ i hi, zero_add, HahnSeries.coeff_single_mul, one_mul]
    exact ih _ (by omega)

end Turns.Reversal.Straight.Flux.Old
