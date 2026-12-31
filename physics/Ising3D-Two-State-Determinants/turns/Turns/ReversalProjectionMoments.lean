import Turns.AxisRuns
import Turns.ReversalDecayMomentPoly
import Mathlib.RingTheory.PowerSeries.Binomial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! # Laurent monomials in the two expansions at the second scale -/
noncomputable section
namespace Turns.Reversal.ProjectionMoments

open PowerSeries Finset
open Turns.Axis (ctCoeff ray)
variable {R : Type*} [CommRing R]

def factor (R : Type*) [CommRing R] (j : ℤ) : R⟦X⟧ :=
  rescale (-1) (binomialSeries R j)

theorem factor_add (j k : ℤ) : factor R (j+k) = factor R j * factor R k := by
  rw [factor, factor, factor, binomialSeries_add, map_mul]

theorem factor_nat (m : ℕ) : factor R ↑m = (1 - X) ^ m := by
  simp [factor, rescale_X, sub_eq_add_neg]

theorem factor_neg (m : ℕ) : factor R (-↑m) = invOneSubPow R m := by
  rw [factor, ← rescale_neg_one_invOneSubPow, rescale_rescale, neg_mul_neg, one_mul,
      rescale_one, RingHom.id_apply]

theorem factor_coeff (j : ℤ) (n : ℕ) :
    coeff n (factor R j) = (-1)^n * (↑(Ring.choose j n) : R) := by
  rw [factor, coeff_rescale, binomialSeries_coeff, zsmul_eq_mul, mul_one]

theorem factor_coeff_nat (m n : ℕ) :
    coeff n (factor R ↑m) = (-1)^n * (m.choose n : R) := by
  rw [factor_coeff, Ring.choose_natCast, Int.cast_natCast]

/-- Opposite rays, with X standing for √a₀. -/
def symPhase (R : Type*) [CommRing R] (j : ℤ) : PowerSeries (LaurentPolynomial R) :=
  ray 1 (factor R j) * ray (-1) (factor R j)

theorem symPhase_add (j k : ℤ) :
    symPhase R (j+k) = symPhase R j * symPhase R k := by
  rw [symPhase, factor_add, map_mul, map_mul, mul_mul_mul_comm, symPhase, symPhase]

theorem symPhase_nat (m : ℕ) :
    symPhase R ↑m =
      ((1 - C (LaurentPolynomial.T 1) * X) *
        (1 - C (LaurentPolynomial.T (-1)) * X)) ^ m := by
  rw [symPhase, factor_nat, map_pow, map_pow, map_sub, map_sub, map_one, map_one,
    Axis.ray_X, Axis.ray_X, mul_pow]

theorem symPhase_inverse (m : ℕ) : symPhase R (-↑m) * symPhase R ↑m = 1 := by
  rw [← symPhase_add, neg_add_cancel, symPhase]
  simp [factor]

/-- Ω applied to V^j, with a₀ now the variable. -/
def omegaSeries (R : Type*) [CommRing R] (j : ℤ) : R⟦X⟧ :=
  mk fun n => ctCoeff (2*n) (symPhase R j)

theorem omega_odd (j : ℤ) (n : ℕ) :
    ctCoeff (2*n+1) (symPhase R j) = 0 :=
  Axis.ctCoeff_odd_rays _ _ _

theorem omega_coeff (j : ℤ) (n : ℕ) :
    coeff n (omegaSeries R j) = (↑(Ring.choose j n) : R)^2 := by
  rw [omegaSeries, coeff_mk, symPhase, Axis.ctCoeff_even_rays, factor_coeff, ← pow_two,
    mul_pow, pow_right_comm, neg_one_sq, one_pow, one_mul]

theorem omega_coeff_nat (m n : ℕ) :
    coeff n (omegaSeries R ↑m) = (m.choose n : R)^2 := by
  rw [omega_coeff, Ring.choose_natCast, Int.cast_natCast]

theorem omega_negative (m : ℕ) :
    omegaSeries R (-↑(m+1)) = mk (fun n => ((n+m).choose m : R)^2) := by
  ext1 n
  rw [omegaSeries, coeff_mk, symPhase, Axis.ctCoeff_even_rays, factor_neg,
    invOneSubPow_val_succ_eq_mk_add_choose, coeff_mk, Nat.add_comm m n, coeff_mk, pow_two]

/-- Remove (-1)^j u^(-j) from (1-z)^j (1-a₀/z)^j where u=1/z. -/
def atInfinity (R : Type*) [CommRing R] (j : ℤ) : PowerSeries R⟦X⟧ :=
  factor R⟦X⟧ j * rescale X (factor R⟦X⟧ j)

theorem atInfinity_add (j k : ℤ) :
    atInfinity R (j+k) = atInfinity R j * atInfinity R k := by
  rw [atInfinity, factor_add, map_mul, mul_mul_mul_comm, atInfinity, atInfinity]

def omegaPlus (R : Type*) [CommRing R] (j : ℤ) : R⟦X⟧ :=
  if j < 0 then 0 else (-1)^j.toNat * coeff j.toNat (atInfinity R j)

theorem omegaPlus_negative {j : ℤ} (h : j < 0) :
    omegaPlus R j = 0 := ite_eq_left h

theorem omegaPlus_nat (m : ℕ) :
    omegaPlus R ↑m = omegaSeries R ↑m := by
  rw [omegaPlus, ite_eq_right (by omega), Int.toNat_natCast, atInfinity, coeff_mul,
    mul_comm, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_mul,
    ← sum_range_reflect]
  have he : ∀ k ∈ range (m + 1), coeff (m.succ - 1 - k) (factor R⟦X⟧ ↑m) *
      coeff (m - (m.succ - 1 - k)) (rescale X (factor R⟦X⟧ ↑m)) * (-1) ^ m =
      X ^ k * ((m.choose k : R⟦X⟧)^2) := by
    intro k hk
    have hl : k ≤ m := Nat.le_of_lt_succ (mem_range.mp hk)
    rw [Nat.succ_sub_one, Nat.sub_sub_self hl, coeff_rescale, factor_coeff_nat,
      factor_coeff_nat, Nat.choose_symm hl]
    have e : (-1 : R⟦X⟧)^(m-k) * (-1)^k * (-1)^m = 1 := by
      rw [← pow_add, Nat.sub_add_cancel hl, ← pow_two, pow_right_comm, neg_one_sq, one_pow]
    linear_combination (X^k * ((m.choose k : R⟦X⟧)^2)) * e
  rw [sum_congr rfl he]
  ext1 n
  rw [map_sum, omega_coeff_nat]
  simp only [← Nat.cast_pow, coeff_mul_natCast, coeff_X_pow]
  rw [sum_eq_single n]
  · simp
  · intro b _ hne
    simp [Ne.symm hne]
  · intro hn
    have hl : m < n := by simp only [mem_range] at hn; omega
    simp [Nat.choose_eq_zero_of_lt hl]

/-- The active-axis projection. -/
def xi (R : Type*) [CommRing R] (j : ℤ) : R⟦X⟧ := omegaPlus R j - omegaSeries R j

theorem xi_eq (j : ℤ) :
    xi R j = if j < 0 then -omegaSeries R j else 0 := by
  unfold xi
  split_ifs with h
  · rw [omegaPlus_negative h, zero_sub]
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le (le_of_not_gt h)
  rw [omegaPlus_nat, sub_self]

theorem signed_eq (j : ℤ) :
    omegaSeries R j + 2 * xi R j =
      if j < 0 then -omegaSeries R j else omegaSeries R j := by
  rw [xi_eq]
  split <;> ring

/-- N_{m+1}. -/
def num (m : ℕ) (a : R) : R :=
  ∑ i ∈ range (m+1), (m.choose i : R)^2 * a^i

theorem omega_nonneg_num (m : ℕ) :
    omegaSeries R ↑m = num m (X : R⟦X⟧) := by
  ext1 n
  rw [omega_coeff_nat, num, map_sum]
  simp only [← Nat.cast_pow, coeff_natCast_mul, coeff_X_pow]
  rw [sum_eq_single n]
  · simp
  · intro b _ hne
    simp [Ne.symm hne]
  · intro hn
    have hl : m < n := by simp only [mem_range] at hn; omega
    simp [Nat.choose_eq_zero_of_lt hl]

theorem omega_neg_num (m : ℕ) :
    (1-X) ^ (2*m+1) * omegaSeries R (-↑(m+1)) = num m X := by
  rw [omega_negative, Decay.Moment.squared_diagonal]
  simp [num]

theorem num_map {S : Type*} [CommRing S] (f : R →+* S) (m : ℕ) (x : R) :
    f (num m x) = num m (f x) := by
  simp [num]

/-- The palindromicity identity only uses x a = 1. -/
theorem num_reciprocal {x a : R} (ha : x * a = 1) (m : ℕ) :
    num m x = x^m * num m a := by
  rw [num, num, ← sum_range_reflect, mul_sum]
  apply sum_congr rfl
  intro k hk
  have hl := Nat.le_of_lt_succ (mem_range.mp hk)
  rw [Nat.add_sub_cancel, Nat.choose_symm hl]
  have e : x^m * a^k = x^(m-k) := by
    calc
      _ = x^(m-k) * (x*a)^k := by
        rw [mul_pow, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hl]
      _ = _ := by rw [ha, one_pow, mul_one]
  rw [← e]
  ring

/-- Relation after clearing denominators in the original length-square X.
The monomial V^j contains the prefactor X^(-j). -/
def Spatial (x : R) : ℤ → R → Prop
  | .ofNat m, c => x^m * c = num m x
  | .negSucc m, c => (1-x)^(2*m+1) * c = x^(m+1) * num m x

theorem Spatial.unique {x : R} (hx : IsUnit x) (hd : IsUnit (1-x))
    {j : ℤ} {c d : R} (hc : Spatial x j c) (he : Spatial x j d) : c = d := by
  cases j with
  | ofNat m => exact (hx.pow m).mul_right_inj.mp (hc.trans he.symm)
  | negSucc m => exact (hd.pow (2*m+1)).mul_right_inj.mp (hc.trans he.symm)

variable {S : Type*} [CommRing S]

/-- Taking the spatial constant term in the original length variable yields
the displayed rational relation. A ring map can be the ordinary inclusion
from power series to Laurent series in the length-square variable. -/
theorem spatial_at_zero (f : R⟦X⟧ →+* S) {u : S} (hu : f X * u = 1) (j : ℤ) :
    Spatial (f X) j (u^j.toNat * (f X)^(-j).toNat * f (omegaSeries R j)) := by
  cases j with
  | ofNat m =>
    change f X ^ m * (u^m * (f X)^(-(m : ℤ)).toNat * f (omegaSeries R ↑m)) = _
    rw [show (-(m : ℤ)).toNat = 0 by omega, pow_zero, mul_one, ← mul_assoc,
      ← mul_pow, hu, one_pow, one_mul, omega_nonneg_num, num_map]
  | negSucc m =>
    change (1-f X)^(2*m+1) * (u^0 * (f X)^(m+1) * f (omegaSeries R (-↑(m+1)))) = _
    have he := congrArg f (omega_neg_num (R := R) m)
    rw [map_mul, map_pow, map_sub, map_one, num_map] at he
    rw [pow_zero, one_mul, mul_left_comm, he]

/-- Re-expand X as a₀⁻¹. Odd denominator degree gives the minus sign for
every negative exponent, independently of the residue characteristic. -/
theorem spatial_at_infinity (f : R⟦X⟧ →+* S) {x : S} (hx : x * f X = 1) (j : ℤ) :
    Spatial x j (f (omegaSeries R j + 2 * xi R j)) := by
  rw [signed_eq]
  cases j with
  | ofNat m =>
    rw [ite_eq_right (show ¬Int.ofNat m < 0 from not_lt_of_ge (Int.natCast_nonneg m))]
    change x^m * f (omegaSeries R ↑m) = _
    rw [omega_nonneg_num, num_map, ← num_reciprocal hx]
  | negSucc m =>
    rw [ite_eq_left (by omega), map_neg]
    change (1-x)^(2*m+1) * -f (omegaSeries R (-↑(m+1))) = _
    have he := congrArg f (omega_neg_num (R := R) m)
    rw [map_mul, map_pow, map_sub, map_one, num_map] at he
    have e : 1 - x = -(x * (1 - f X)) := by rw [mul_sub, mul_one, hx, neg_sub]
    rw [e, (odd_two_mul_add_one m).neg_pow, mul_pow, neg_mul_neg, mul_assoc, he,
      num_reciprocal hx, ← mul_assoc, ← pow_add, show m+1+m=2*m+1 by omega]

theorem spatial_iff (f : R⟦X⟧ →+* S) {x : S} (hx : x * f X = 1) (j : ℤ) (v : S) :
    Spatial x j v ↔ v = f (omegaSeries R j + 2 * xi R j) := by
  have hu : IsUnit x := IsUnit.of_mul_eq_one _ hx
  have hw : IsUnit (1 - (X : R⟦X⟧)) :=
    IsUnit.of_mul_eq_one _ ((mul_comm _ _).trans (mk_one_mul_one_sub_eq_one R))
  have hw' : IsUnit (1 - x) := by
    rw [show 1 - x = -(x * f (1 - X)) by rw [map_sub, map_one, mul_sub, mul_one, hx, neg_sub]]
    exact (hu.mul (hw.map f)).neg
  exact ⟨fun h => Spatial.unique hu hw' h (spatial_at_infinity f hx j),
    fun h => h.symm ▸ spatial_at_infinity f hx j⟩

end Turns.Reversal.ProjectionMoments
