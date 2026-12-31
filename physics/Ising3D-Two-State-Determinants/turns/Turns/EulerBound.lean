import Turns.Decay
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.RingTheory.PowerSeries.Log

/-!
# Bounded logarithms of uniformly small perturbations

If the coefficients of `A - 1` have a common small scalar factor `π`,
one fixed power of `π` clears all denominators of `log A`. The coefficient
ring may carry phase variables. A compatible linear functional extracts,
for example, their constant term.
-/

namespace Turns.Euler

open PowerSeries Finset

variable {R : Type*} [CommRing R]

/-- The prime-to-three part of the logarithm denominator is a unit. The
factor `π^k` pays for its 3-part after one uniform scalar multiplication. -/
theorem log_denominators (hun : ∀ n : ℕ, ¬3 ∣ n → IsUnit (n : R))
    {π : R} {e : ℕ} (he : (3 : R) ∣ π ^ e) :
    ∃ c : ℕ, ∀ k : ℕ, k ≠ 0 → (k : R) ∣ π ^ (c + k) := by
  obtain ⟨c, hc⟩ := Decay.log_clearing e
  refine ⟨c, fun k hk => ?_⟩
  have hle := Nat.le_log_of_pow_le (by decide : 1 < 3)
    (Nat.le_of_dvd (Nat.pos_of_ne_zero hk)
      ((Nat.prime_three.pow_dvd_iff_le_factorization hk).mpr (le_refl (k.factorization 3))))
  have hu := hun _ (Nat.not_dvd_ordCompl Nat.prime_three hk)
  have hd : (3 : R) ^ k.factorization 3 ∣ π ^ (c + k) := by
    have h := pow_dvd_pow_of_dvd he (k.factorization 3)
    rw [← pow_mul] at h
    exact h.trans (pow_dvd_pow _ ((Nat.mul_le_mul_left e
      (show k.factorization 3 ≤ 1 + Nat.log 3 k by omega)).trans (hc k)))
  have h := mul_dvd_mul hd (show (↑(k / 3 ^ k.factorization 3) : R) ∣ 1 from hu.dvd)
  rw [mul_one, ← Nat.cast_ofNat (n := 3), ← Nat.cast_pow, ← Nat.cast_mul,
    Nat.ordProj_mul_ordCompl_eq_self] at h
  exact h

variable {K : Type*} [Field K] [CharZero K]

private theorem log_term {ι : R →+* K} {π : R} {c k : ℕ}
    (hk : k ≠ 0) (hd : (k : R) ∣ π ^ (c + k)) (a : R) :
    ι (π ^ c) * (algebraMap ℚ K ((-1 : ℚ) ^ (k + 1) / k) * ι (π ^ k * a)) ∈ ι.range := by
  obtain ⟨b, hb⟩ := hd
  refine RingHom.mem_range.mpr ⟨(-1) ^ (k + 1) * b * a, ?_⟩
  have hk' : (k : K) ≠ 0 := Nat.cast_ne_zero.mpr hk
  rw [map_div₀, map_natCast, map_pow (algebraMap ℚ K), map_neg, map_one]
  have hx : ι (π ^ c) * ι (π ^ k * a) = (k : K) * ι b * ι a := by
    rw [← map_mul, ← mul_assoc, ← pow_add, hb, map_mul, map_mul, map_natCast]
  rw [mul_left_comm, hx, mul_assoc (k : K), ← mul_assoc, div_mul_cancel₀ _ hk']
  simp [mul_assoc]

/-- `T` is an integral model of the phase algebra `S`. The compatibility
of `φ` and `ψ` means the linear projection preserves integral coefficients. -/
theorem bounded_projected_log {T S : Type*} [CommRing T] [Algebra R T]
    [CommRing S] [Algebra ℚ S] (ι : R →+* K) (j : T →+* S)
    (φ : T →ₗ[R] R) (ψ : S →ₗ[ℚ] K) (hproj : ∀ a, ψ (j a) = ι (φ a))
    (hun : ∀ n : ℕ, ¬3 ∣ n → IsUnit (n : R))
    {π : R} {e : ℕ} (he : (3 : R) ∣ π ^ e)
    {A : PowerSeries S} (hA : constantCoeff A = 1)
    {B : PowerSeries T} (hB : A - 1 = PowerSeries.map j (π • B)) :
    ∃ c : ℕ, ∀ n : ℕ, ι (π ^ c) * ψ (coeff n (logOf A)) ∈ ι.range := by
  classical
  obtain ⟨c, hc⟩ := log_denominators hun he
  refine ⟨c, fun n => ?_⟩
  have hs : HasSubst (A - 1) := HasSubst.of_constantCoeff_zero' (by simp [hA])
  have hf := coeff_subst_finite' hs (PowerSeries.log S) n
  rw [logOf_eq, coeff_subst' hs, finsum_eq_sum_of_support_subset _ (s := hf.toFinset)
    (by rw [hf.coe_toFinset]), map_sum, Finset.mul_sum]
  apply ι.range.sum_mem
  intro k _
  rw [smul_eq_mul, coeff_log]
  by_cases hk : k = 0
  · simp [hk]
  rw [ite_eq_right hk, ← Algebra.smul_def, map_smul, Algebra.smul_def,
    hB, ← map_pow, smul_pow, coeff_map, coeff_smul, hproj, map_smul, smul_eq_mul]
  exact log_term hk (hc k hk) _

end Turns.Euler
