import Turns.Identity
import Turns.SeedProduct

/-!
# From integral interpolation to the cubic pressure

The logarithmic derivative of a unit is determined through degree `N` by the
unit's coefficients through degree `N`. Compare the walk recurrence with the
one for the fourth power of the integral exponential of the pressure.
-/

namespace Turns.Lift

open Finset Seed

variable {T : Walk.Blocks ℂ} {U : ℕ → ℂ} {Λ d : ℕ → ℤ} {N : ℕ}

private theorem recurrence_of_expJet (hd : d 0 = 0) (hΛ : ExpJet d Λ N)
    (heq : ∀ n ≤ N, U n = (Λ n : ℂ)) (n : ℕ) (hn : n + 1 ≤ N) :
    ((n + 1 : ℕ) : ℂ) * U (n + 1) =
      ∑ k ∈ range (n + 1), (d (k + 1) : ℂ) * U (n - k) := by
  have h := hΛ.2 (n + 1) hn
  rw [conv, sum_range_succ', hd, zero_mul, add_zero] at h
  simp only [Nat.succ_sub_succ_eq_sub] at h
  rw [heq _ hn, ← Int.cast_natCast, ← Int.cast_mul, h, Int.cast_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [Int.cast_mul, heq _ (by omega)]

/-- Equality of the integral units forces equality of their Euler logarithmic
derivatives. The top summand of each convolution uses the unit coefficient one. -/
theorem moment_of_expJet (hU : U 0 = 1)
    (hrec : ∀ n : ℕ, ((n + 1 : ℕ) : ℂ) * U (n + 1) =
      ∑ k ∈ range (n + 1), -Walk.moment T (k + 1) * U (n - k))
    (hd : d 0 = 0) (hΛ : ExpJet d Λ N)
    (heq : ∀ n ≤ N, U n = (conv (conv Λ Λ) (conv Λ Λ) n : ℂ))
    (n : ℕ) (hn : n + 1 ≤ N) :
    -Walk.moment T (n + 1) = (4 : ℂ) * d (n + 1) := by
  have hfour := (hΛ.product hΛ).product (hΛ.product hΛ)
  have hcast (k : ℕ) : ((d k + d k + (d k + d k) : ℤ) : ℂ) = 4 * d k := by
    simp only [Int.cast_add]
    ring
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have h := (hrec n).symm.trans (recurrence_of_expJet (by simp [hd]) hfour heq n hn)
    simp only [hcast, sum_range_succ, Nat.sub_self, hU, mul_one] at h
    have he :
        (∑ k ∈ range n, -Walk.moment T (k + 1) * U (n - k)) =
        ∑ k ∈ range n, 4 * (d (k + 1) : ℂ) * U (n - k) := by
      refine sum_congr rfl fun k hk => ?_
      have hkn := mem_range.mp hk
      rw [ih k hkn (by omega)]
    rw [he] at h
    exact add_left_cancel h

/-- The factor four in the target unit cancels the multiplier `1/4`. -/
theorem pressure_of_expJet (hU : U 0 = 1)
    (hrec : ∀ n : ℕ, ((n + 1 : ℕ) : ℂ) * U (n + 1) =
      ∑ k ∈ range (n + 1), -Walk.moment T (k + 1) * U (n - k))
    (hd : d 0 = 0) (hΛ : ExpJet d Λ N)
    (heq : ∀ n ≤ N, U n = (conv (conv Λ Λ) (conv Λ Λ) n : ℂ))
    (hpress : ∀ n ≤ N, (d n : ℚ) = n * Pressure.coeff n) (n : ℕ) (hn : n ≤ N) :
    PowerSeries.coeff n ((1 / 4 : ℂ) • Walk.ctLogDet T) =
      algebraMap ℚ ℂ (Pressure.coeff n) := by
  rw [PowerSeries.coeff_smul, smul_eq_mul]
  cases n with
  | zero => rw [Walk.ct_zero, mul_zero, Pressure.coeff_zero, map_zero]
  | succ n =>
    have hne : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero n)
    have hd' := congrArg (algebraMap ℚ ℂ) (hpress (n + 1) hn)
    rw [map_intCast, map_mul, map_natCast, Nat.cast_succ] at hd'
    rw [← mul_right_inj' hne, mul_left_comm, Walk.ct_mul,
      moment_of_expJet hU hrec hd hΛ heq n hn, hd']
    ring

/-- The integral exponential of the actual pressure realizes the finite
recurrence at every truncation order. -/
theorem pressure_expJet {A : PowerSeries ℤ} (hA : PowerSeries.constantCoeff A = 1)
    (he : (PowerSeries.exp ℚ).subst Pressure.series = PowerSeries.map (Int.castRingHom ℚ) A)
    (N : ℕ) :
    ExpJet Pressure.V (fun n => PowerSeries.coeff n A) N := by
  simpa only [PowerSeries.coeff_mk] using
    expJet_of_deriv hA (Pressure.exp_euler_series hA he) N

private theorem V_vanish (n : ℕ) (hn : n = 0 ∨ n = 2 ∨ n % 2 = 1) :
    Pressure.V n = 0 := by
  apply Int.cast_injective (α := ℚ)
  rw [Pressure.V_cast, Int.cast_zero]
  rcases hn with rfl | rfl | hodd
  · simp
  · rw [Pressure.coeff_two, mul_zero]
  · rw [show n = 2 * (n / 2) + 1 from by omega, Pressure.coeff_odd, mul_zero]

private theorem expJet_vanish (hΛ : ExpJet d Λ N)
    (hd : ∀ n : ℕ, n = 0 ∨ n = 2 ∨ n % 2 = 1 → d n = 0)
    (n : ℕ) (hn : n ≤ N) (hp : n = 2 ∨ n % 2 = 1) : Λ n = 0 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    apply Int.eq_of_mul_eq_mul_left (Int.natCast_ne_zero.mpr (show n ≠ 0 by omega))
    rw [hΛ.2 n hn, mul_zero, conv]
    refine sum_eq_zero fun k hk => ?_
    have hkn := mem_range.mp hk
    by_cases h : k = 0 ∨ k = 2 ∨ k % 2 = 1
    · rw [hd k h, zero_mul]
    · rw [ih (n - k) (by omega) (by omega) (by omega), mul_zero]

/-- Only the 36 even degrees from four through 74 need interpolation.
Parity and absence of quadratic terms supply all omitted coefficients. -/
theorem pressure_of_even (hU : U 0 = 1) (hU2 : U 2 = 0)
    (hUodd : ∀ n, n % 2 = 1 → U n = 0)
    (hrec : ∀ n : ℕ, ((n + 1 : ℕ) : ℂ) * U (n + 1) =
      ∑ k ∈ range (n + 1), -Walk.moment T (k + 1) * U (n - k))
    (hΛ : ExpJet Pressure.V Λ 74)
    (heq : ∀ i : Fin 36, U (2 * i.val + 4) =
      (conv (conv Λ Λ) (conv Λ Λ) (2 * i.val + 4) : ℂ))
    (n : ℕ) (hn : n ≤ 74) :
    PowerSeries.coeff n ((1 / 4 : ℂ) • Walk.ctLogDet T) =
      algebraMap ℚ ℂ (Pressure.coeff n) := by
  refine pressure_of_expJet hU hrec (V_vanish 0 (Or.inl rfl)) hΛ ?_
    (fun k _ => Pressure.V_cast k) n hn
  intro m hm
  have hfour := (hΛ.product hΛ).product (hΛ.product hΛ)
  by_cases hz : m = 0
  · rw [hz, hU, hfour.1, Int.cast_one]
  by_cases hp : m = 2 ∨ m % 2 = 1
  · have hzero := expJet_vanish hfour
      (fun i hi => by simp only [V_vanish i hi, add_zero]) m hm hp
    rw [hzero, Int.cast_zero]
    rcases hp with rfl | hodd
    · exact hU2
    · exact hUodd m hodd
  let i : Fin 36 := ⟨m / 2 - 2, by omega⟩
  rw [show m = 2 * i.val + 4 from by dsimp [i]; omega]
  exact heq i

end Turns.Lift
