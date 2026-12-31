import Turns.Pressure
import Turns.CircuitThreshold

/-!
# The initial term of the cubic pressure unit

Since the pressure starts in degree four, the terms of degrees below eight
in its exponential minus one agree with the pressure itself. Integrality of
the exponential bounds all remaining terms at every prime.
-/

namespace Turns.Circuit

open PowerSeries

/-- The nonconstant part of the pressure unit, in the bond variable. -/
noncomputable def unitTail : PowerSeries ℚ :=
  (PowerSeries.exp ℚ).subst Pressure.series - 1

private theorem pressure_low (n : ℕ) (hn : n < 4) : Pressure.coeff n = 0 := by
  rcases (show n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 by omega) with rfl | rfl | rfl | rfl
  · exact Pressure.coeff_zero
  · exact Pressure.coeff_odd 0
  · exact Pressure.coeff_two
  · exact Pressure.coeff_odd 1

/-- Below degree eight only the constant and linear terms in the
exponential expansion can contribute. -/
theorem unitTail_coeff (n : ℕ) (hn : n < 8) : coeff n unitTail = Pressure.coeff n := by
  have h₀ : constantCoeff Pressure.series = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    exact Pressure.coeff_zero
  have hord : Pressure.series.order = ↑(4 : ℕ) := by
    refine order_eq_nat.mpr ⟨?_, pressure_low⟩
    change Pressure.coeff 4 ≠ 0
    rw [Pressure.coeff_four]
    norm_num
  rw [unitTail, map_sub, coeff_subst' (HasSubst.of_constantCoeff_zero' h₀),
    finsum_eq_sum_of_support_subset _ (s := Finset.range 2)]
  · simp [Finset.sum_range_succ, coeff_exp, Pressure.coeff]
  · intro k hk
    rw [Finset.mem_coe, Finset.mem_range]
    by_contra! hk'
    have hz : coeff n (Pressure.series ^ k) = 0 := by
      apply coeff_of_lt_order
      rw [order_pow, hord, nsmul_eq_mul, ← ENat.natCast_mul, ENat.natCast_lt_natCast]
      omega
    exact (Function.mem_support.mp hk) (by rw [hz, smul_zero])

theorem unitTail_constant : constantCoeff unitTail = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, unitTail_coeff 0 (by decide), Pressure.coeff_zero]

/-- All coefficients of the pressure unit minus one are integral at every prime. -/
theorem unitTail_integral (p n : ℕ) : 0 ≤ padicValRat p (coeff n unitTail) := by
  obtain ⟨Λ, _, hΛ⟩ := Pressure.exp_integral
  have he : unitTail = PowerSeries.map (Int.castRingHom ℚ) (Λ - 1) := by
    rw [unitTail, hΛ, map_sub, map_one]
  rw [he, coeff_map]
  rw [Int.coe_castRingHom, padicValRat.of_int]
  exact Int.natCast_nonneg _

private theorem unitTail_low (n : ℕ) (hn : n < 4) : coeff n unitTail = 0 :=
  (unitTail_coeff n (by omega)).trans (pressure_low n hn)

/-- The threshold gives a unique initial term for the actual pressure unit. -/
theorem unitTail_initial {p m : ℕ} [Fact p.Prime] (hm : 0 < m) :
    ∃ d : ℕ, 0 < d ∧ Initial p unitTail (threshold p m) ((m : ℚ) + 1 / ((p : ℚ) - 1)) d :=
  threshold_initial hm unitTail_low
    ((unitTail_coeff 4 (by decide)).trans Pressure.coeff_four)
    ((unitTail_coeff 5 (by decide)).trans (Pressure.coeff_odd 2))
    ((unitTail_coeff 6 (by decide)).trans Pressure.coeff_six)
    (unitTail_integral p)

end Turns.Circuit
