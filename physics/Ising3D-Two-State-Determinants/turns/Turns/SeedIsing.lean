import Turns.Seed
import Turns.PressureTwo

/-! # The scalar witness at the cubic Ising target

The mod-two support of the exponential of the bulk pressure comes from
`Turns.Pressure.exp_mod_two`. The rational table in `Turns.SeedPressure`
is not a hypothesis of the main result.
-/

namespace Turns.Seed

open PowerSeries

/-- The full triangular determinant unit has the required fourth-power
residue for any integral representative of the Ising exponential. -/
theorem seed74_ising (Λ : PowerSeries ℤ) (hΛ : constantCoeff Λ = 1)
    (he : (PowerSeries.exp ℚ).subst Pressure.series = PowerSeries.map (Int.castRingHom ℚ) Λ)
    (n : ℕ) (hn : n ≤ 74) :
    conv scalarUnit scalarUnit n % 2 = coeff n (Λ ^ 4) % 2 := by
  have h := seed74 scalar_exp scalar_exp_q (Λ := fun k => coeff k Λ)
    (Pressure.exp_mod_two Λ hΛ he) n hn
  rw [h]
  have eq : conv (fun k => coeff k Λ) (fun k => coeff k Λ) = fun k => coeff k (Λ * Λ) :=
    funext (conv_coeff Λ Λ)
  rw [eq, conv_coeff, show Λ ^ 4 = Λ * Λ * (Λ * Λ) by ring]

/-- The integer coefficient equations hold through degree 74. The target
and the unit are exhibited, with no individual pressure coefficients assumed. -/
theorem seed74_exists :
    ∃ Λ : PowerSeries ℤ, ∃ U : ℕ → ℤ,
      constantCoeff Λ = 1 ∧
      (PowerSeries.exp ℚ).subst Pressure.series = PowerSeries.map (Int.castRingHom ℚ) Λ ∧
      ExpJet (fun n => if n = 0 then 0 else -Walk.moment seedBlocks n) U 74 ∧
      ∀ n ≤ 74, U n % 2 = coeff n (Λ ^ 4) % 2 := by
  obtain ⟨Λ, hΛ, he⟩ := Pressure.exp_integral
  exact ⟨Λ, _, hΛ, he, seed_exp, seed74_ising Λ hΛ he⟩

end Turns.Seed
