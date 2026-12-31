import Turns.CircuitDerivative
import Turns.CircuitEuler
import Turns.CircuitNonneg
import Turns.CircuitDenominator
import Turns.CircuitIntegralBinomial
import Turns.CircuitPressure

/-!
# Local bounds for the Ising pressure unit

Here `r` denotes the reciprocal of the multiplier in the logarithm identity.
The pressure series is the cubic Ising series in the bond variable.
-/

open PowerSeries

namespace Turns.Circuit

variable {p m : ℕ} [hp : Fact p.Prime] {r β : ℚ}

/-- The exact denominator bound, including the two competing terms at three. -/
theorem denominator_bound (hm : 0 < m) (hr : padicValRat p r = -(m : ℤ))
    (h : ScaleIntegral p β (unitPower r unitTail)) : threshold p m ≤ β := by
  obtain ⟨d, hd, hinit⟩ := unitTail_initial (p := p) hm
  exact unitPower_lower hm hr unitTail_constant hd hinit h

/-- At a strictly positive scale the integral pressure power reduces to one. -/
theorem pressure_reduces (hβ : 0 < β) (h : ScaleIntegral p β (unitPower r unitTail)) :
    ReducesToOne p β (unitPower r unitTail) := by
  by_cases hr : 0 ≤ padicValRat p r
  · obtain ⟨Λ, _, hΛ⟩ := Pressure.exp_integral
    have ht : unitTail = PowerSeries.map (Int.castRingHom ℚ) (Λ - 1) := by
      rw [unitTail, hΛ, map_sub, map_one]
    refine ⟨unitPower_constant r unitTail_constant, ?_⟩
    intro n hn hne
    obtain ⟨s, hs, _⟩ := unitPower_sum r unitTail_constant n
    rw [hs] at hne ⊢
    apply sub_lt_iff_lt_add.mp
    refine valuation_sum_gt (fun k _ hprod => ?_) hne
    rw [zero_sub, padicValRat.mul (left_ne_zero_of_mul hprod) (right_ne_zero_of_mul hprod)]
    refine lt_of_lt_of_le (neg_neg_of_pos (mul_pos (Nat.cast_pos.mpr hn) hβ))
      (Int.cast_nonneg (add_nonneg (binom_integral hr k) ?_))
    rw [ht, ← map_pow, coeff_map]
    have hv (z : ℤ) : 0 ≤ padicValRat p ((Int.castRingHom ℚ) z) := by
      change 0 ≤ padicValRat p (z : ℚ)
      rw [padicValRat.of_int]
      exact Int.natCast_nonneg _
    exact hv _
  · let m := (-padicValRat p r).toNat
    have hm : 0 < m := by unfold m; omega
    have hv : padicValRat p r = -(m : ℤ) := by unfold m; omega
    obtain ⟨_, _, hinit⟩ := unitTail_initial (p := p) hm
    exact unitPower_reduces hm hv unitTail_constant hinit (denominator_bound hm hv h)

/-- Integrality at a nonpositive scale rules out a denominator at this prime. -/
theorem reciprocal_integral (hβ : β ≤ 0) (h : ScaleIntegral p β (unitPower r unitTail)) :
    0 ≤ padicValRat p r := by
  by_contra! hr
  let m := (-padicValRat p r).toNat
  have hm : 0 < m := by unfold m; omega
  have hv : padicValRat p r = -(m : ℤ) := by unfold m; omega
  exact (threshold_pos (p := p) hm).not_ge ((denominator_bound hm hv h).trans hβ)

/-- If the pressure power is integral at every finite prime before scaling,
the reciprocal of the logarithm multiplier is an integer. -/
theorem reciprocal_integer (h : ∀ p : ℕ, p.Prime → ScaleIntegral p 0 (unitPower r unitTail)) :
    ∃ z : ℤ, (z : ℚ) = r := by
  refine ⟨r.num, Rat.intCast_num_of_den_eq_one ?_⟩
  by_contra hden
  obtain ⟨q, hq, hd⟩ := Nat.exists_prime_and_dvd hden
  let : Fact q.Prime := ⟨hq⟩
  have hv := reciprocal_integral le_rfl (h q hq)
  rw [padicValRat_def] at hv
  have hpos := one_le_multiplicity_of_dvd r.den_nz hd
  have hor := r.num_or_den_zero_padicVal hq
  omega

/-- The same integrality hypothesis gives the nonnegative lower bound at
all primes, by taking the Euler derivative and using the pressure congruences. -/
theorem pressure_scale_nonneg (hr : r ≠ 0) (h : ScaleIntegral p β (unitPower r unitTail)) :
    0 ≤ β := by
  have hv := h.euler (unitPower_constant r unitTail_constant) (unitPower_euler r)
  refine scale_nonneg (p := p) hr fun n => ?_
  specialize hv n
  rw [coeff_mk] at hv
  exact hv

/-- In the multiplier convention of the determinant identity the denominator
order is `vₚ(λ)`. Its positive values force a strictly positive scale. -/
theorem multiplier_bound {μ : ℚ} (hm : 0 < m) (hv : padicValRat p μ = m)
    (h : ScaleIntegral p β (unitPower μ⁻¹ unitTail)) :
    0 < threshold p m ∧ threshold p m ≤ β :=
  ⟨threshold_pos hm, denominator_bound hm (by rw [padicValRat.inv, hv]) h⟩

end Turns.Circuit
