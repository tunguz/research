import Turns.PressureTransferLog
import Turns.PressureTransferDigits
import Turns.Euler
import Ising.Shared.Analysis.PowerSeries.LogDerivative
import Ising.Shared.Analysis.PowerSeries.LogSubstMul
import Ising.Shared.Arithmetic.Integrality.GaussCongruence

/-!
# Euler congruences for each finite box

The logarithm recurrence computes the coefficients of the Euler derivative
of a single integral polynomial with constant term one. The prime-power
congruences therefore apply before taking any signed sum of boxes.
-/

namespace Turns.Pressure

open Ising3D

private theorem box_unit (m : Fin 3 → ℕ) :
    cubAG_Au m =
      PowerSeries.map (Int.castRingHom ℚ) (isoPoly (bonds (box m)) : PowerSeries ℤ) := by
  ext i
  rw [cubAG_Au, cubAG_Aser, PowerSeries.coeff_mk, PowerSeries.coeff_map,
    Polynomial.coeff_coe]
  split_ifs with h
  · rw [h, coeff_zero_isoPoly, map_one]
  · exact cubAG_A_eq_coeff_isoPoly m i

/-- The integer table from the transfer is exactly the ghost sequence of
the free-box polynomial in the squared variable. -/
theorem box_ghost_series (L W Z : ℕ) :
    let A := (isoPoly (bonds (box ![L, W, Z])) : PowerSeries ℤ)
    PowerSeries.mk (fun n ↦ boxLogScaled n (isoCount L W Z)) * A =
      PowerSeries.X * PowerSeries.derivative A := by
  let m := ![L, W, Z]
  let A := (isoPoly (bonds (box m)) : PowerSeries ℤ)
  let P := (PowerSeries.log ℚ).subst (cubAG_Au m - 1)
  have hA : PowerSeries.constantCoeff A = 1 := by
    rw [Polynomial.constantCoeff_coe, coeff_zero_isoPoly]
  have hP : PowerSeries.constantCoeff P = 0 := by
    refine PowerSeries.constantCoeff_subst_eq_zero ?_ _ PowerSeries.constantCoeff_log
    rw [map_sub, map_one, sub_eq_zero]
    exact cubAG_constantCoeff_Au m
  have hExp : (PowerSeries.exp ℚ).subst P = PowerSeries.map (Int.castRingHom ℚ) A :=
    (exp_log_subst_eq_self (σ := Unit) (cubAG_constantCoeff_Au m)).trans (box_unit m)
  obtain ⟨V, hV, hv⟩ := exists_logDerivative P hP A hA hExp
  have h : PowerSeries.mk (fun n ↦ boxLogScaled n (isoCount L W Z)) = V := by
    ext n
    apply Int.cast_injective (α := ℚ)
    rw [PowerSeries.coeff_mk, boxLogScaled_eq n _ m (isoCount_eq L W Z),
      cubAG_coeff_logP_two_mul, ← coeff_X_mul_derivative, hv, PowerSeries.coeff_map]
    rfl
  rw [h]
  exact hV

theorem box_ghost_congruence (L W Z : ℕ) {p : ℕ} (hp : p.Prime) (n : ℕ) (hn : 0 < n) :
    (p : ℤ) ^ (n.factorization p + 1) ∣
      boxLogScaled (p * n) (isoCount L W Z) - boxLogScaled n (isoCount L W Z) := by
  have hA : PowerSeries.constantCoeff
      (isoPoly (bonds (box ![L, W, Z])) : PowerSeries ℤ) = 1 := by
    rw [Polynomial.constantCoeff_coe, coeff_zero_isoPoly]
  simpa only [PowerSeries.coeff_mk] using
    Euler.logDerivative_congruence hA (box_ghost_series L W Z) hp n hn

/-- The box contribution at index 12 reduces modulo three to index 4. -/
theorem box_ghost_three (L W Z : ℕ) :
    (3 : ℤ) ∣ boxLogScaled 12 (isoCount L W Z) - boxLogScaled 4 (isoCount L W Z) :=
  dvd_trans (dvd_pow_self _ (Nat.succ_ne_zero _))
    (box_ghost_congruence L W Z Nat.prime_three 4 (by decide))

end Turns.Pressure
