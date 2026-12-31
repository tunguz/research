import Turns.CycleTraceAxisDiagonal
import Turns.CycleTraceAxisFast
import Turns.CycleTraceAxisSlow
import Turns.PrecisionAxis

/-!
# Projection of the evaluated phase polynomial

The Laurent polynomial used for the pole estimate agrees at every Taylor
degree with the lattice constant term. The proof proceeds through the two
rescaled ray series and applies even when an arbitrary other factor on
the same axis has been collected into a polynomial in τ and Δ.
-/
noncomputable section
namespace Turns.Leading.TraceWord.Phase

open PowerSeries CycleSeries
open CycleBoth (ct OnAxis liftPower liftPowerRingHom)
open scoped Polynomial

variable (j : Fin 3)

theorem raw_eq_lift (s n m : ℕ) :
    raw ℤ j s n m = liftPower ((1-X : ℤ⟦X⟧)^s) *
      CycleBoth.phase (j,true) (Decay.tauUnit ℤ ^ ((m : ℤ) - n)).val *
      CycleBoth.phase (j,false) (Decay.tauUnit ℤ ^ ((m : ℤ) - n)).val := by
  rw [raw, axisPair, ← CycleBoth.liftPowerRingHom_apply, map_pow, map_sub, map_one,
    CycleBoth.liftPowerRingHom_apply, CycleBoth.liftPower_X, mul_assoc]

theorem raw_onAxis (s n m : ℕ) : OnAxis j (raw ℤ j s n m) := by
  rw [raw_eq_lift]
  exact OnAxis.pure _ _ _

theorem ct_raw (s n m : ℕ) : ct (raw ℤ j s n m) = pairedAxes ℤ s n m := by
  rw [raw_eq_lift, CycleBoth.ct_lift_pair]
  rfl

theorem fastProduct_onAxis (n m : ℕ) (dagger : Bool) (h : dagger = true → 0 < n) :
    OnAxis j (fastProduct ℤ j n dagger * delta ℤ j ^ m) := by
  cases dagger
  · rw [fastProduct_false]
    exact raw_onAxis _ _ _ _
  rw [fastProduct_true _ _ _ _ (h rfl)]
  have hu : OnAxis j (-2 : S ℤ) := by
    rw [← one_add_one_eq_two]
    exact ((OnAxis.one j).add (OnAxis.one j)).neg
  exact ((hu.mul (raw_onAxis j _ _ _)).add (raw_onAxis j _ _ _)).add (raw_onAxis j _ _ _)

theorem ct_fastProduct (n m : ℕ) (dagger : Bool) (h : dagger = true → 0 < n) :
    ct (fastProduct ℤ j n dagger * delta ℤ j ^ m) = diagonalMarked dagger n m := by
  cases dagger
  · rw [fastProduct_false, ct_raw]
    rfl
  rw [fastProduct_true _ _ _ _ (h rfl)]
  simp only [diagonalMarked, ↓reduceIte, neg_mul, two_mul, CycleBoth.ct_add, CycleBoth.ct_neg,
    ct_raw]

theorem atTau_lift (p : ℤ[X]) :
    atTau ℤ p = liftPower (↑(p.comp (1 - Polynomial.X))) := by
  rw [← CycleBoth.liftPowerRingHom_apply]
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, Polynomial.add_comp, Polynomial.coe_add, map_add, hp, hq]
  | monomial n r =>
    have hc : atTau ℤ (Polynomial.C r) = (r : S ℤ) := Polynomial.eval₂_C _ _
    have hx : atTau ℤ Polynomial.X = 1 - X^2 := Polynomial.eval₂_X _ _
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, hc, hx,
      Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
      Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_C, Polynomial.coe_sub,
      Polynomial.coe_one, Polynomial.coe_X, map_mul, map_pow, map_sub, map_one,
      show C r = (r : ℤ⟦X⟧) by simp, map_intCast,
      CycleBoth.liftPowerRingHom_apply,
      CycleBoth.liftPower_X]

theorem evaluate_sum (n : ℕ) (dagger : Bool) (p : Phase) :
    evaluate ℤ j n dagger p = ∑ m ∈ p.support,
      liftPower (↑((p.coeff m).comp (1 - Polynomial.X))) *
        (fastProduct ℤ j n dagger * delta ℤ j ^ m) := by
  change fastProduct ℤ j n dagger * Polynomial.eval₂ (atTau ℤ) (delta ℤ j) p = _
  rw [Polynomial.eval₂_eq_sum, Polynomial.sum_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [atTau_lift, mul_left_comm]

theorem evaluate_onAxis (n : ℕ) (dagger : Bool) (p : Phase) (h : dagger = true → 0 < n) :
    OnAxis j (evaluate ℤ j n dagger p) := by
  rw [evaluate_sum]
  exact OnAxis.sum _ _ fun m _ => (OnAxis.lift _ _).mul (fastProduct_onAxis j n m dagger h)

theorem ct_evaluate (n : ℕ) (dagger : Bool) (p : Phase) (h : dagger = true → 0 < n) :
    ct (evaluate ℤ j n dagger p) = Decay.expand (integrate dagger n p) := by
  rw [evaluate_sum, CycleBoth.ct_sum, expand_integrate _ _ _ h, Polynomial.sum_def]
  exact Finset.sum_congr rfl fun m _ => by
    rw [CycleBoth.ct_lift_mul, ct_fastProduct j n m dagger h]

end Turns.Leading.TraceWord.Phase
