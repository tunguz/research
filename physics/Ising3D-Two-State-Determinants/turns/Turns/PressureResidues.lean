import Turns.PressureCube
import Turns.PressureTwenty
import Turns.EulerDegree

/-!
# Certified pressure data for the residue calculations

The normalized coefficients through degree 20 are consequences of the
finite transfer. The residue modulo three of the exponential through
degree 24 then needs only one further input, at degree 24 itself.
-/

namespace Turns.Pressure

theorem z_eighteen : z 18 = 100505204 := by
  apply Int.cast_injective (α := ℚ)
  rw [z_cast, coeff_eighteen]
  norm_num

/-- The degree-18 divided row is the actual pressure target. -/
theorem divided_target (q : ℤ) :
    3 * Residue.dividedTarget q = q * z 18 - (q * z 6) ^ 3 := by
  rw [Residue.dividedTarget_exact, z_eighteen, Euler.z_table_le_twelve 6 (by decide)]
  rfl

/-- Integer normalization of all pressure entries checked by the finite transfer. -/
theorem z_table_le_twenty (n : ℕ) (hn : n ≤ 20) : z n = Residue.pressure n := by
  rcases le_or_gt n 12 with hl | hl
  · exact Euler.z_table_le_twelve n hl
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
  · have h₁ : 7 ≤ k := by omega
    have h₂ : k ≤ 10 := by omega
    apply Int.cast_injective (α := ℚ)
    rw [z_cast]
    interval_cases k <;>
      norm_num [Residue.pressure, coeff_fourteen, coeff_sixteen, coeff_eighteen, coeff_twenty]
  · exact Euler.z_table_odd k (by omega)

/-- The actual exponential coefficients through degree 20, before reduction. -/
theorem exp_table_le_twenty (n : ℕ) (hn : n ≤ 20) :
    PowerSeries.coeff n Euler.pressureUnit = Euler.lambdaTable n :=
  Euler.lambda_coeff Euler.pressureUnit_spec.1 Euler.pressureUnit_derivative (by omega)
    (fun i hi => z_table_le_twenty i (by omega))

/-- At every degree `n`, the coefficient of `X Λ'` is a multiple of 12. -/
theorem exp_dvd (n : ℕ) :
    (12 : ℤ) ∣ (n : ℤ) * PowerSeries.coeff n Euler.pressureUnit := by
  rw [← Ising3D.coeff_X_mul_derivative, ← Euler.pressureUnit_derivative, PowerSeries.coeff_mul]
  apply Finset.dvd_sum
  intro i _
  rw [PowerSeries.coeff_mk, V]
  exact (dvd_mul_right _ _).mul_right _

theorem exp_odd (k : ℕ) : PowerSeries.coeff (2*k+1) Euler.pressureUnit = 0 := by
  apply Int.cast_injective (α := ℚ)
  obtain ⟨E, _, he⟩ := Ising3D.exp_isotropicSeries_integral
  have he' := Euler.pressureUnit_spec.2
  have hexp : (PowerSeries.exp ℚ).subst series =
      PowerSeries.map (Int.castRingHom ℚ) (PowerSeries.expand 2 two_ne_zero E) := by
    rw [PowerSeries.map_expand, ← he]
    exact (PowerSeries.expand_subst 2 two_ne_zero
      (PowerSeries.HasSubst.of_constantCoeff_zero' Ising3D.constantCoeff_isotropicSeries) _).symm
  have hc := congrArg (PowerSeries.coeff (2*k+1)) (he'.symm.trans hexp)
  simpa [PowerSeries.coeff_map, PowerSeries.coeff_expand, show ¬2 ∣ 2*k+1 by omega] using hc

/-- Unconditional exponential residues through degree 23. -/
theorem exp_mod_three (n : ℕ) (hn : n < 24) :
    PowerSeries.coeff n Euler.pressureUnit % 3 = if n = 0 ∨ n = 6 ∨ n = 12 then 1 else 0 := by
  rcases le_or_gt n 20 with hl | hl
  · rw [exp_table_le_twenty n hl]
    have h : ∀ k : Fin 21, Euler.lambdaTable k.val % 3 =
        if k.val = 0 ∨ k.val = 6 ∨ k.val = 12 then 1 else 0 := by decide
    exact h ⟨n, Nat.lt_succ_of_le hl⟩
  have h' : 21 ≤ n := by omega
  have h'' : n ≤ 23 := by omega
  interval_cases n
  · rw [show 21 = 2*10+1 from rfl, exp_odd]
    decide
  · have h := exp_dvd 22
    norm_num at h ⊢
    omega
  · rw [show 23 = 2*11+1 from rfl, exp_odd]
    decide

theorem exp_mod_three_of_z24 (h24 : z 24 % 3 = 0) (n : ℕ) (hn : n ≤ 24) :
    PowerSeries.coeff n Euler.pressureUnit % 3 =
      if n = 0 ∨ n = 6 ∨ n = 12 then 1 else if n = 24 then 2 else 0 :=
  Euler.pressureUnit_mod_three (by rw [z_eighteen]; decide) h24 n hn

end Turns.Pressure
