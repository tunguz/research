import Ising.Shared.Consequences.Arithmetic.EulerExposed
import Ising.Shared.Lattice.Series.SixDvdEnergyCoeff
import Ising.Shared.Arithmetic.Integrality.EulerIntegral
import Ising.Shared.Arithmetic.Integrality.GaussCongruence
import Ising.Shared.Analysis.PowerSeries.LogDerivative

/-!
# Cubic Ising pressure in the walk variable

The Ising library uses the variable `q = tanh(K)^2`. Here the exponent counts
individual bonds, so that `t = tanh K` and `q = t^2`. The formal series is the
reduced zero-field pressure with the elementary spin and bond factors removed.
The free-boundary interpretation is proved in `Turns.PressureBox`.
-/

noncomputable section

namespace Turns.Pressure

open Ising3D

/-- Reduced pressure `F₃(t) = p(t²)`. -/
def series : PowerSeries ℚ := PowerSeries.expand 2 two_ne_zero isotropicSeries

/-- `f_n = [t^n] F₃(t)`. -/
def coeff (n : ℕ) : ℚ := PowerSeries.coeff n series

theorem coeff_even (k : ℕ) : coeff (2 * k) = PowerSeries.coeff k isotropicSeries :=
  PowerSeries.coeff_expand_mul 2 two_ne_zero _ _

theorem coeff_odd (k : ℕ) : coeff (2 * k + 1) = 0 :=
  PowerSeries.coeff_expand_of_not_dvd 2 two_ne_zero _ (by omega)

theorem coeff_zero : coeff 0 = 0 := by
  change coeff (2 * 0) = 0
  rw [coeff_even, PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_isotropicSeries]

theorem coeff_two : coeff 2 = 0 := (coeff_even 1).trans coeff_one_isotropicSeries

theorem coeff_four : coeff 4 = 3 := (coeff_even 2).trans coeff_two_isotropicSeries

theorem coeff_six : coeff 6 = 22 := (coeff_even 3).trans coeff_three_isotropicSeries

theorem coeff_eight : coeff 8 = 375 / 2 := (coeff_even 4).trans coeff_four_isotropicSeries

theorem coeff_ten : coeff 10 = 1980 := (coeff_even 5).trans coeff_five_isotropicSeries

theorem coeff_twelve : coeff 12 = 24044 := (coeff_even 6).trans coeff_six_isotropicSeries

/-- The normalized coefficients `z_n = n f_n / 12` are in fact integers. -/
theorem integral (n : ℕ) : ∃ k : ℤ, (n : ℚ) * coeff n = 12 * k := by
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
  · obtain ⟨k, hk⟩ := exists_int_natCast_mul_coeff_isotropicSeries_eq_six_mul m
    refine ⟨k, ?_⟩
    rw [coeff_even, Nat.cast_mul, mul_assoc, hk]
    norm_num
    ring
  · exact ⟨0, by rw [coeff_odd, mul_zero, Int.cast_zero, mul_zero]⟩

/-- Normalization used in the walk equations. -/
def z (n : ℕ) : ℤ := (integral n).choose

/-- Euler derivative coefficient of the reduced pressure. -/
def V (n : ℕ) : ℤ := 12 * z n

theorem V_cast (n : ℕ) : (V n : ℚ) = (n : ℚ) * coeff n := by
  rw [V, Int.cast_mul, (integral n).choose_spec]
  norm_num [z]

theorem z_cast (n : ℕ) : (z n : ℚ) = (n : ℚ) * coeff n / 12 := by
  rw [(integral n).choose_spec, z]
  ring

theorem V_four : V 4 = 12 := by
  apply Int.cast_injective (α := ℚ)
  rw [V_cast, coeff_four]
  norm_num

theorem V_twelve : V 12 = 12 * 24044 := by
  apply Int.cast_injective (α := ℚ)
  rw [V_cast, coeff_twelve]
  norm_num

/-- The exponential of the reduced pressure has integer coefficients. -/
theorem exp_integral : ∃ Λ : PowerSeries ℤ, PowerSeries.constantCoeff Λ = 1 ∧
    (PowerSeries.exp ℚ).subst series = PowerSeries.map (Int.castRingHom ℚ) Λ := by
  obtain ⟨E, hE, he⟩ := exp_isotropicSeries_integral
  refine ⟨PowerSeries.expand 2 two_ne_zero E, ?_, ?_⟩
  · rw [PowerSeries.constantCoeff_expand, hE]
  · rw [PowerSeries.map_expand, ← he]
    exact (PowerSeries.expand_subst 2 two_ne_zero
      (PowerSeries.HasSubst.of_constantCoeff_zero' constantCoeff_isotropicSeries) _).symm

/-- The same integral series realizes the integer sequence `V` by logarithmic
differentiation, without inversion in a field. -/
theorem exp_euler_series {Λ : PowerSeries ℤ} (hΛ : PowerSeries.constantCoeff Λ = 1)
    (h : (PowerSeries.exp ℚ).subst series = PowerSeries.map (Int.castRingHom ℚ) Λ) :
    PowerSeries.mk V * Λ = PowerSeries.X * PowerSeries.derivative Λ := by
  have h₀ : PowerSeries.constantCoeff series = 0 := by
    rw [series, PowerSeries.constantCoeff_expand, constantCoeff_isotropicSeries]
  obtain ⟨a, ha, hXa⟩ := exists_logDerivative series h₀ Λ hΛ h
  have eq : PowerSeries.mk V = a := by
    ext n
    apply Int.cast_injective (α := ℚ)
    rw [PowerSeries.coeff_mk, V_cast, coeff, ← coeff_X_mul_derivative, hXa,
      PowerSeries.coeff_map]
    rfl
  exact eq.symm ▸ ha

theorem exists_euler_series : ∃ Λ : PowerSeries ℤ, PowerSeries.constantCoeff Λ = 1 ∧
    PowerSeries.mk V * Λ = PowerSeries.X * PowerSeries.derivative Λ := by
  obtain ⟨Λ, hΛ, h⟩ := exp_integral
  exact ⟨Λ, hΛ, exp_euler_series hΛ h⟩

end Turns.Pressure
