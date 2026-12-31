import Turns.Pressure
import Turns.Residue
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.Factorization.Basic

/-!
# The first degree obstruction at the exceptional point

Work with the reductions over a residue domain. A rational exponent can be
cleared by raising both sides to integer powers. Both signs of the exponent
are covered, without defining a fractional power in positive characteristic.

For the actual pressure the first nonconstant degree modulo three is proved
from the low coefficients. The expansion through degree 24 uses only two
additional residues, at degrees 18 and 24.
-/

namespace Turns.Euler

open PowerSeries

variable {R : Type*} [CommRing R] {F G : R⟦X⟧}

private theorem order_zero_of_constantCoeff_ne_zero (h : constantCoeff F ≠ 0) :
    F.order = 0 := by
  by_contra hn
  exact h (order_ne_zero_iff_constCoeff_eq_zero.mp hn)

private theorem constantCoeff_eq_one_of_order (h : (F - 1).order ≠ 0) :
    constantCoeff F = 1 := by
  simpa [sub_eq_zero] using order_ne_zero_iff_constCoeff_eq_zero.mp h

variable [IsDomain R]

/-- Unit rescaling of the indeterminate preserves the first nonconstant degree. -/
theorem order_rescale_sub_one {s : R} (hs : s ≠ 0) {d : ℕ} (h : (F - 1).order = d) :
    (rescale s F - 1).order = d := by
  rw [← map_one (rescale s), ← map_sub, order_eq_nat]
  obtain ⟨hd, hlt⟩ := order_eq_nat.mp h
  constructor
  · rw [coeff_rescale]
    exact mul_ne_zero (pow_ne_zero _ hs) hd
  · intro i hi
    rw [coeff_rescale, hlt i hi, mul_zero]

section Prime

variable (p : ℕ) [CharP R p]

/-- The geometric factor of a prime-to-`p` power has nonzero constant term. -/
theorem order_pow_sub_one_of_not_dvd (h : constantCoeff F = 1) {n : ℕ} (hn : ¬ p ∣ n) :
    (F ^ n - 1).order = (F - 1).order := by
  have hc : constantCoeff (∑ i ∈ Finset.range n, F ^ i) ≠ 0 := by
    simpa [map_sum, h] using (CharP.cast_eq_zero_iff R p n).not.mpr hn
  rw [← geom_sum_mul, order_mul, order_zero_of_constantCoeff_ne_zero hc, zero_add]

/-- In characteristic `p`, a positive power multiplies the first nonconstant
degree by exactly the `p`-part of the exponent. -/
theorem order_pow_sub_one [Fact p.Prime] (h : constantCoeff F = 1) {n : ℕ} (hn : n ≠ 0) :
    (F ^ n - 1).order = (p ^ n.factorization p : ℕ) • (F - 1).order := by
  let : CharP R⟦X⟧ p := charP_of_injective_ringHom C_injective p
  have hpow : F ^ n = (F ^ (ordCompl[p] n)) ^ (p ^ n.factorization p) := by
    rw [← pow_mul, Nat.mul_comm, Nat.ordProj_mul_ordCompl_eq_self]
  have hfr := sub_pow_char_pow (p := p) (F ^ (ordCompl[p] n)) 1 (n.factorization p)
  rw [one_pow] at hfr
  rw [hpow, ← hfr, order_pow,
      order_pow_sub_one_of_not_dvd p h (Nat.not_dvd_ordCompl (Fact.out : p.Prime) hn)]

end Prime

/-- Inversion preserves the first nonconstant degree for series of constant term one. -/
theorem order_sub_one_of_mul_eq_one (h : F * G = 1) :
    (F - 1).order = (G - 1).order := by
  have hu : IsUnit F := ⟨⟨F, G, h, mul_comm G F |>.trans h⟩, rfl⟩
  have he : F * (G - 1) = -(F - 1) := by rw [mul_sub, h, mul_one, neg_sub]
  have ht := congrArg order he
  rwa [order_mul, order_zero_of_isUnit hu, zero_add, order_neg, eq_comm] at ht

theorem six_mul_three_pow_ne (r s : ℕ) : 3 ^ r * 6 ≠ 3 ^ s * 36 := by
  intro h
  have hd : 2 ∣ 3 ^ r := ⟨3 ^ s * 3, by omega⟩
  exact (by decide : ¬2 ∣ 3) (Nat.prime_two.dvd_of_dvd_pow hd)

/-- The reductions at the exceptional point and at unit scale cannot match.
The first degree of `Λ` is six and the exceptional norm starts in degree 36.
The two conclusions correspond to the two possible signs of the multiplier. -/
theorem exceptional_no_match [CharP R 3] {Λ N : R⟦X⟧}
    (hΛ : (Λ - 1).order = 6) (hN : (N - 1).order = 36)
    {s : R} (hs : s ≠ 0) {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (rescale s Λ) ^ a ≠ N ^ b ∧ (rescale s Λ) ^ a * N ^ b ≠ 1 := by
  have hL : (rescale s Λ - 1).order = 6 := order_rescale_sub_one (d := 6) hs hΛ
  have cL := constantCoeff_eq_one_of_order (F := rescale s Λ) (by rw [hL]; decide)
  have cN := constantCoeff_eq_one_of_order (F := N) (by rw [hN]; decide)
  have hn : ((rescale s Λ) ^ a - 1).order ≠ (N ^ b - 1).order := by
    rw [order_pow_sub_one 3 cL ha, order_pow_sub_one 3 cN hb, hL, hN, nsmul_eq_mul, nsmul_eq_mul]
    exact_mod_cast six_mul_three_pow_ne (a.factorization 3) (b.factorization 3)
  exact ⟨fun e => hn (by rw [e]), fun e => hn (order_sub_one_of_mul_eq_one e)⟩

section Pressure

/-- Exact coefficients of the integral exponential through degree 24.
These are certified by multiplication using the integer logarithmic derivative. -/
def lambdaTable : ℕ → ℤ
  | 0 => 1
  | 4 => 3
  | 6 => 22
  | 8 => 192
  | 10 => 2046
  | 12 => 24853
  | 14 => 329334
  | 16 => 4649601
  | 18 => 68884356
  | 20 => 1059830112
  | 22 => 16809862992
  | 24 => 273374177222
  | _ => 0

theorem lambdaTable_recurrence (n : ℕ) (hn : n ≤ 24) :
    (n : ℤ) * lambdaTable n = ∑ i ∈ Finset.range n,
      (12 * Residue.pressure (i + 1)) * lambdaTable (n - (i + 1)) := by
  have h : ∀ j : Fin 25, (j.val : ℤ) * lambdaTable j.val = ∑ i ∈ Finset.range j.val,
      (12 * Residue.pressure (i + 1)) * lambdaTable (j.val - (i + 1)) := by decide +kernel
  exact h ⟨n, Nat.lt_succ_of_le hn⟩

theorem z_table_odd (k : ℕ) (hk : 2 * k + 1 ≤ 24) :
    Pressure.z (2 * k + 1) = Residue.pressure (2 * k + 1) := by
  have he : ∀ i : Fin 12, Residue.pressure (2 * i.val + 1) = 0 := by decide
  rw [he ⟨k, by omega⟩]
  apply Int.cast_injective (α := ℚ)
  rw [Pressure.z_cast, Pressure.coeff_odd, mul_zero, zero_div, Int.cast_zero]

theorem z_table_le_twelve (n : ℕ) (hn : n ≤ 12) : Pressure.z n = Residue.pressure n := by
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
  · have hk : k ≤ 6 := by omega
    apply Int.cast_injective (α := ℚ)
    rw [Pressure.z_cast]
    interval_cases k <;>
      norm_num [Residue.pressure, Pressure.coeff_zero, Pressure.coeff_two,
        Pressure.coeff_four, Pressure.coeff_six, Pressure.coeff_eight,
        Pressure.coeff_ten, Pressure.coeff_twelve]
  · exact z_table_odd k (by omega)

variable {Λ : PowerSeries ℤ}

/-- A triangular recurrence over the integers determines the coefficients
before reduction modulo three, including at multiples of three. -/
theorem lambda_coeff (h₀ : constantCoeff Λ = 1)
    (h : mk Pressure.V * Λ = X * derivative Λ)
    {n : ℕ} (hn : n ≤ 24) (hz : ∀ i ≤ n, Pressure.z i = Residue.pressure i) :
    coeff n Λ = lambdaTable n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn₀ : n = 0
    · subst n
      rw [coeff_zero_eq_constantCoeff, h₀]
      rfl
    apply mul_left_cancel₀ (show (n : ℤ) ≠ 0 by omega)
    rw [← Ising3D.coeff_X_mul_derivative, ← h, coeff_mul, lambdaTable_recurrence n hn,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => coeff i (mk Pressure.V) * coeff j Λ), Finset.sum_range_succ']
    have hv : coeff 0 (mk Pressure.V) = 0 := by
      rw [coeff_mk, Pressure.V, hz 0 (by omega)]
      rfl
    rw [hv, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun i hi => ?_
    replace hi := Finset.mem_range.mp hi
    rw [coeff_mk, Pressure.V, hz (i+1) hi,
      ih (n - (i+1)) (by omega) (by omega) (fun j hj => hz j (by omega))]

/-- The first degree is unconditional. Only the pressure through degree six is needed. -/
theorem lambda_order (K : Type*) [Field K] [CharP K 3]
    (h₀ : constantCoeff Λ = 1) (h : mk Pressure.V * Λ = X * derivative Λ) :
    (PowerSeries.map (Int.castRingHom K) Λ - 1).order = 6 := by
  have hcoeff (i : ℕ) (hi : i ≤ 6) :
      coeff i (PowerSeries.map (Int.castRingHom K) Λ) = (lambdaTable i : K) := by
    rw [coeff_map, lambda_coeff h₀ h (by omega) (fun j hj => z_table_le_twelve _ (by omega))]
    rfl
  apply (order_eq_nat (n := 6)).mpr
  constructor
  · rw [map_sub, hcoeff _ le_rfl, coeff_one, ite_eq_right (by decide), sub_zero,
        Ne, CharP.intCast_eq_zero_iff K 3]
    decide
  · intro i hi
    rw [map_sub, hcoeff i hi.le, coeff_one]
    have h3 : (3 : K) = 0 := by simpa using CharP.cast_eq_zero K 3
    interval_cases i <;> simp [lambdaTable, h3]

/-- The integral series whose rational image is the exponential of the pressure. -/
noncomputable def pressureUnit : PowerSeries ℤ := Pressure.exp_integral.choose

theorem pressureUnit_spec : constantCoeff pressureUnit = 1 ∧
    (exp ℚ).subst Pressure.series = PowerSeries.map (Int.castRingHom ℚ) pressureUnit :=
  Pressure.exp_integral.choose_spec

theorem pressureUnit_derivative : mk Pressure.V * pressureUnit = X * derivative pressureUnit :=
  Pressure.exp_euler_series pressureUnit_spec.1 pressureUnit_spec.2

theorem pressureUnit_order (K : Type*) [Field K] [CharP K 3] :
    (PowerSeries.map (Int.castRingHom K) pressureUnit - 1).order = 6 :=
  lambda_order K pressureUnit_spec.1 pressureUnit_derivative

/- Substitute the proved low coefficients and the odd zeros. In degrees at
most 24 a summand cannot involve two coefficients of degree greater than 12. -/
private noncomputable def shortZ (n : ℕ) : ℤ :=
  if n ≤ 12 ∨ ¬2 ∣ n then Residue.pressure n else Pressure.z n

private noncomputable def shortA (n : ℕ) : ℤ :=
  if n ≤ 12 then lambdaTable n else coeff n pressureUnit

private theorem shortA_eq (n : ℕ) : shortA n = coeff n pressureUnit := by
  unfold shortA
  split
  · exact (lambda_coeff pressureUnit_spec.1 pressureUnit_derivative (by omega)
      (fun i hi => z_table_le_twelve i (by omega))).symm
  · rfl

private theorem shortZ_eq (n : ℕ) (hn : n ≤ 24) : shortZ n = Pressure.z n := by
  unfold shortZ
  split
  · rename_i h
    rcases h with h | h
    · exact (z_table_le_twelve n h).symm
    obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
    · exact (h (dvd_mul_right 2 k)).elim
    exact (z_table_odd k hn).symm
  · rfl

private theorem short_rec (n : ℕ) (hn : n ≤ 24) :
    (n : ℤ) * shortA n =
      ∑ j ∈ Finset.range (n + 1), 12 * shortZ j * shortA (n - j) := by
  rw [shortA_eq, ← Ising3D.coeff_X_mul_derivative, ← pressureUnit_derivative, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => coeff i (mk Pressure.V) * coeff j pressureUnit)]
  refine Finset.sum_congr rfl fun i hi => ?_
  replace hi := Finset.mem_range.mp hi
  rw [coeff_mk, Pressure.V, shortZ_eq _ (by omega), shortA_eq]

set_option maxHeartbeats 1000000 in
/-- Through degree 24 the pressure exponential reduces to
`1 + X^6 + X^12 + 2 X^24`. Only two additional residues are required.
Keeping the integer equations until after elimination lets the unknown
`z 14` cancel at degree 18. -/
theorem pressureUnit_mod_three (h18 : Pressure.z 18 % 9 = 8) (h24 : Pressure.z 24 % 3 = 0)
    (n : ℕ) (hn : n ≤ 24) :
    coeff n pressureUnit % 3 = if n = 0 ∨ n = 6 ∨ n = 12 then 1 else if n = 24 then 2 else 0 := by
  rcases le_or_gt n 12 with hl | hl
  · rw [lambda_coeff pressureUnit_spec.1 pressureUnit_derivative hn
        (fun i hi => z_table_le_twelve i (by omega))]
    have ht : ∀ i : Fin 13, lambdaTable i.val % 3 =
        if i.val = 0 ∨ i.val = 6 ∨ i.val = 12 then 1 else if i.val = 24 then 2 else 0 := by decide
    exact ht ⟨n, Nat.lt_succ_of_le hl⟩
  have r13 := short_rec 13 (by decide)
  have r14 := short_rec 14 (by decide)
  have r15 := short_rec 15 (by decide)
  have r16 := short_rec 16 (by decide)
  have r17 := short_rec 17 (by decide)
  have r18 := short_rec 18 (by decide)
  have r19 := short_rec 19 (by decide)
  have r20 := short_rec 20 (by decide)
  have r21 := short_rec 21 (by decide)
  have r22 := short_rec 22 (by decide)
  have r23 := short_rec 23 (by decide)
  have r24 := short_rec 24 le_rfl
  simp [Finset.sum_range_succ, shortZ, shortA, Residue.pressure, lambdaTable]
    at r13 r14 r15 r16 r17 r18 r19 r20 r21 r22 r23 r24
  interval_cases n <;> simp <;> omega

end Pressure

/-- No unit rescaling or nonzero rational multiplier can give the exceptional
norm. The hypothesis on the norm is the binomial recurrence through degree 36
after rescaling. No pressure data beyond the proved low degrees are needed. -/
theorem exceptional_pressure_no_match {K : Type*} [Field K] [CharP K 3]
    {N : PowerSeries K} {c s : K} (hc : c ≠ 0) (hN : Residue.NormReduction N c)
    (hs : s ≠ 0) {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (rescale s (PowerSeries.map (Int.castRingHom K) pressureUnit)) ^ a ≠ N ^ b ∧
    (rescale s (PowerSeries.map (Int.castRingHom K) pressureUnit)) ^ a * N ^ b ≠ 1 :=
  exceptional_no_match (pressureUnit_order K) (Residue.norm_order hc hN) hs ha hb

end Turns.Euler
