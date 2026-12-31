import Turns.Euler
import Turns.Pressure

/-!
# Euler arithmetic for the cubic pressure

The exact integral exponential supplies the hypotheses of the general
Euler-product lemmas. Here both the ghost sequence and its normalization
are the actual cubic Ising coefficients.
-/

noncomputable section

namespace Turns.Pressure

theorem V_ghost (n : ℕ) : V n = Euler.ghost (Euler.exponents (PowerSeries.mk V)) n := by
  obtain ⟨_, hΛ, hV⟩ := exists_euler_series
  simpa only [PowerSeries.coeff_mk] using Euler.coeff_eq_ghost hΛ hV n

/-- All-prime congruence, including primes dividing the index. -/
theorem V_congruence {p : ℕ} (hp : p.Prime) (n : ℕ) (hn : 0 < n) :
    (p : ℤ) ^ (n.factorization p + 1) ∣ V (p * n) - V n := by
  obtain ⟨_, hΛ, hV⟩ := exists_euler_series
  simpa only [PowerSeries.coeff_mk] using Euler.logDerivative_congruence hΛ hV hp n hn

theorem V_three (r : ℕ) :
    (3 : ℤ) ∣ V (4 * 3 ^ r) ∧ ¬(9 : ℤ) ∣ V (4 * 3 ^ r) :=
  Euler.pressure_three (V_congruence Nat.prime_three) V_four V_twelve r

/-- The normalized pressure coefficients at the indicated indices are
3-adic units. -/
theorem z_unit (r : ℕ) : ¬(3 : ℤ) ∣ z (4 * 3 ^ r) := by
  rintro ⟨k, hk⟩
  apply (V_three r).2
  exact ⟨4 * k, by rw [V, hk]; ring⟩

/-- The residue is constant from degree 12 onward along this sequence. -/
theorem z_residue (r : ℕ) : z (4 * 3 ^ (r + 1)) % 3 = 2 := by
  induction r with
  | zero =>
    have h := V_twelve
    rw [V] at h
    change z 12 % 3 = 2
    omega
  | succ r ih =>
    have h : (9 : ℤ) ∣ V (4 * 3 ^ (r + 1 + 1)) - V (4 * 3 ^ (r + 1)) := by
      let n := 4 * 3 ^ (r + 1)
      have hn : 0 < n := by unfold n; positivity
      have h3 : 3 ∣ n := dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _
      have hval : 1 ≤ n.factorization 3 :=
        (Nat.prime_three.pow_dvd_iff_le_factorization hn.ne').mp (by simpa using h3)
      rw [show 4 * 3 ^ (r + 1 + 1) = 3 * n by unfold n; ring]
      exact dvd_trans (show (9 : ℤ) ∣ (3 : ℤ) ^ (n.factorization 3 + 1) from
        pow_dvd_pow 3 (show 2 ≤ n.factorization 3 + 1 by omega))
        (V_congruence Nat.prime_three n hn)
    rw [V, V] at h
    omega

end Turns.Pressure
