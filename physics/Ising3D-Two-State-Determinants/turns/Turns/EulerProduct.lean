import Turns.EulerFactor
import Turns.EulerPole
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.Ring

/-!
# Euler products and reduction of the multiplicative constant term

For the pole argument it is important to allow an arbitrary coefficient ring in the
factorization. We use a parameter inside each factor, `1 - α d * X^d`, in place
of the integer exponents of the ordinary pressure Euler product.
-/

namespace Turns.Euler
open PowerSeries Finset
noncomputable section

variable {R : Type*} [CommRing R]

/-- Construct the factors successively by correcting the coefficient in the next degree. -/
def partialProduct (A : PowerSeries R) : ℕ → PowerSeries R
  | 0 => 1
  | n + 1 => partialProduct A n *
      (1 - C (coeff (n + 1) (partialProduct A n - A)) * X ^ (n + 1))

def parameters (A : PowerSeries R) : ℕ → R
  | 0 => 0
  | n + 1 => coeff (n + 1) (partialProduct A n - A)

theorem partialProduct_succ (A : PowerSeries R) (n : ℕ) :
    partialProduct A (n + 1) =
      partialProduct A n * (1 - C (parameters A (n + 1)) * X ^ (n + 1)) := rfl

theorem partialProduct_eq_prod (A : PowerSeries R) (n : ℕ) :
    partialProduct A n = ∏ i ∈ range n,
      (1 - C (parameters A (i + 1)) * X ^ (i + 1)) := by
  induction n with
  | zero => rw [partialProduct, prod_range_zero]
  | succ n ih => rw [partialProduct_succ, ih, prod_range_succ]

theorem partialProduct_one (A : PowerSeries R) (n : ℕ) :
    constantCoeff (partialProduct A n) = 1 := by
  induction n with
  | zero => rw [partialProduct, map_one]
  | succ n ih => simp [partialProduct_succ, ih]

/-- Coefficientwise factorization. The first `n` factors suffice through degree `n`. -/
theorem partialProduct_dvd {A : PowerSeries R} (hA : constantCoeff A = 1) (n : ℕ) :
    X ^ (n + 1) ∣ partialProduct A n - A := by
  induction n with
  | zero => simp [partialProduct, X_dvd_iff, hA]
  | succ n ih =>
    rw [partialProduct_succ, mul_sub, mul_one, ← mul_assoc, sub_right_comm, X_pow_dvd_iff]
    intro j hj
    rw [map_sub, coeff_mul_X_pow']
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl | h
    · rw [ite_eq_left le_rfl, Nat.sub_self, coeff_mul_C, coeff_zero_eq_constantCoeff_apply,
        partialProduct_one, one_mul, parameters, sub_self]
    · rw [ite_eq_right h.not_ge, sub_zero]
      exact X_pow_dvd_iff.mp ih j h

private def partialGhost (A : PowerSeries R) (n : ℕ) : PowerSeries R :=
  -(∑ i ∈ range n, factorGhost (i + 1) (parameters A (i + 1)))

private theorem partialGhost_mul (A : PowerSeries R) (n : ℕ) :
    partialGhost A n * partialProduct A n = X * derivative (partialProduct A n) := by
  induction n with
  | zero => simp [partialProduct, partialGhost]
  | succ n ih =>
    have hs : partialGhost A (n + 1) =
        partialGhost A n + -factorGhost (n + 1) (parameters A (n + 1)) := by
      rw [partialGhost, partialGhost, sum_range_succ, neg_add]
    rw [hs, partialProduct_succ, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    generalize ha : parameters A (n + 1) = a
    calc
      _ = partialGhost A n * partialProduct A n * (1 - C a * X ^ (n + 1)) +
          (-factorGhost (n + 1) a * (1 - C a * X ^ (n + 1))) * partialProduct A n := by ring
      _ = _ := by rw [ih, factorGhost_mul (n + 1) (Nat.succ_pos _)]; ring

private theorem X_pow_dvd_X_derivative {B : PowerSeries R} {n : ℕ} (h : X ^ n ∣ B) :
    X ^ n ∣ X * derivative B := by
  rw [X_pow_dvd_iff] at *
  rintro (_ | i) hi
  · rw [coeff_zero_X_mul]
  · rw [coeff_succ_X_mul, coeff_derivative, h _ hi, zero_mul]

private theorem coeff_partialGhost (A : PowerSeries R) (n : ℕ) :
    coeff n (partialGhost A n) = -poleGhost (parameters A) n := by
  have hs : n.divisors ⊆ range (n + 1) := by
    intro d hd
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_dvd
      (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hd).2) (Nat.dvd_of_mem_divisors hd)))
  have h0 : factorGhost 0 (parameters A 0) = 0 := by
    ext i
    simp [coeff_factorGhost]
  rw [partialGhost, map_neg, neg_inj, poleGhost]
  have he : (∑ i ∈ range (n + 1), factorGhost i (parameters A i)) =
      ∑ i ∈ range n, factorGhost (i + 1) (parameters A (i + 1)) := by
    rw [sum_range_succ', h0, add_zero]
  rw [← he, map_sum]
  refine (sum_subset (f := fun i => coeff n (factorGhost i (parameters A i))) hs ?_).symm.trans ?_
  · intro i _ hi
    rw [coeff_factorGhost, ite_eq_right (mt Nat.mem_divisors.mpr hi)]
  · refine sum_congr rfl fun i hi => ?_
    rw [coeff_factorGhost, ite_eq_left (Nat.mem_divisors.mp hi)]

/-- The actual logarithmic derivative of an integral unit is the negative
divisor sum built from its Euler parameters. -/
theorem coeff_eq_neg_poleGhost {A V : PowerSeries R} (hA : constantCoeff A = 1)
    (hv : V * A = X * derivative A) (n : ℕ) :
    coeff n V = -poleGhost (parameters A) n := by
  have hu : IsUnit A := isUnit_iff_constantCoeff.mpr (hA.symm ▸ isUnit_one)
  have hd := partialProduct_dvd hA n
  have he : X ^ (n + 1) ∣ (partialGhost A n - V) * A := by
    have hx := dvd_sub (X_pow_dvd_X_derivative hd) (dvd_mul_of_dvd_right hd (partialGhost A n))
    rw [map_sub, mul_sub, ← partialGhost_mul, ← hv] at hx
    convert hx using 1
    ring
  have hc := X_pow_dvd_iff.mp (hu.dvd_mul_right.mp he) n (Nat.lt_succ_self _)
  rw [map_sub, sub_eq_zero, coeff_partialGhost] at hc
  exact hc.symm

/-- The pole obstruction of the cyclic argument. If `t A'/A` decays
p-adically, then the entire power series reduces to one. The target
may be any reduced residue ring of characteristic `p`. -/
theorem reduction_of_logDerivative_decay [IsDomain R] {p : ℕ}
    (hp : p.Prime) (hp0 : (p : R) ≠ 0) {A V : PowerSeries R}
    (hA : constantCoeff A = 1) (hv : V * A = X * derivative A)
    (hdecay : ∀ k : ℕ, ∃ N, ∀ n ≥ N, (p : R) ^ k ∣ coeff n V)
    {S : Type*} [CommRing S] [IsReduced S] (ρ : R →+* S) (hρ : ρ p = 0) :
    PowerSeries.map ρ A = 1 := by
  have h : ∀ k : ℕ, ∃ N, ∀ n ≥ N, (p : R) ^ k ∣ poleGhost (parameters A) n := by
    simpa only [coeff_eq_neg_poleGhost hA hv, dvd_neg] using hdecay
  have hf := reduction_of_poleGhost_decay hp hp0 (parameters A) h ρ hρ
  have hm : ∀ n, PowerSeries.map ρ (partialProduct A n) = 1 := by
    intro n
    induction n with
    | zero => rw [partialProduct, map_one]
    | succ n ih =>
      rw [partialProduct_succ, map_mul, ih, map_sub, map_one, map_mul, map_C,
        hf _ (Nat.succ_pos _), map_zero, zero_mul, sub_zero, one_mul]
  ext n
  have hc := X_pow_dvd_iff.mp (partialProduct_dvd hA n) n (Nat.lt_succ_self _)
  rw [map_sub, sub_eq_zero] at hc
  rw [coeff_map, ← hc, ← coeff_map, hm]

end
end Turns.Euler
