import Turns.ReversalStraightForms
import Turns.Pressure
import Mathlib.RingTheory.PowerSeries.WellKnown

/-!
# Arbitrary inverse moments on the inactive straight axis

The two rays of 1/L are geometric series in opposite phase directions.
Taking the constant term pairs equal exponents. This proof bounds the pole
of the paired series and computes its highest coefficient by induction on
one of the ray counts. It does not require the full numerator formula.
-/

noncomputable section
namespace Turns.Reversal.Straight.Axis

open PowerSeries
variable {K : Type*} [Field K] [CharZero K]

/-- Pair rays of multiplicities i+1 and j+1. -/
def pair (i j : ℕ) : K⟦X⟧ :=
  mk fun n => ((i+n).choose i : K) * ((j+n).choose j : K)

omit [CharZero K] in
theorem coeff_pair (i j n : ℕ) :
    coeff n (pair i j : K⟦X⟧) =
      coeff n ((mk 1 : K⟦X⟧)^(i+1)) * coeff n ((mk 1 : K⟦X⟧)^(j+1)) := by
  rw [mk_one_pow_eq_mk_choose_add,mk_one_pow_eq_mk_choose_add,pair,coeff_mk,coeff_mk,coeff_mk]

omit [CharZero K] in
theorem raise (i j : ℕ) :
    ((i+1 : ℕ) : K⟦X⟧) * pair (i+1) j =
      ((i+1 : ℕ) : K⟦X⟧) * pair i j + X * derivative (pair i j) := by
  ext n
  rw [coeff_natCast_mul, map_add, coeff_natCast_mul, Ising3D.coeff_X_mul_derivative,
    pair, pair, coeff_mk, coeff_mk]
  have hc : ((i+n+1 : ℕ) : K) * ((i+n).choose i : K) =
      ((i+1+n).choose (i+1) : K) * ((i+1 : ℕ) : K) := by
    rw [show i+1+n = i+n+1 by omega]
    rw [← Nat.cast_mul, ← Nat.cast_mul, Nat.add_one_mul_choose_eq]
  push_cast at hc ⊢
  linear_combination -((j+n).choose j : K) * hc

omit [CharZero K] in
theorem numerator_step (i j : ℕ) (P : Polynomial K)
    (h : (1-X)^(i+j+1) * pair i j = (P : K⟦X⟧)) :
    ((i+1 : ℕ) : K⟦X⟧) * ((1-X)^(i+1+j+1) * pair (i+1) j) =
      (1-X) * (((i+1 : ℕ) : K⟦X⟧) * (P : K⟦X⟧) + X * derivative (P : K⟦X⟧)) +
      X * ((i+j+1 : ℕ) : K⟦X⟧) * (P : K⟦X⟧) := by
  rw [← h, Derivation.leibniz, smul_eq_mul, smul_eq_mul, derivative_pow,
    map_sub, derivative_one, derivative_X, Nat.add_sub_cancel]
  rw [show i+1+j+1 = i+j+1+1 by omega, pow_succ (1-X : K⟦X⟧) (i+j+1)]
  have hr := raise (K := K) i j
  rw [show i + j + 1 = (i + j).succ by rfl]
  simp only [pow_succ]
  linear_combination (1-X)^(i+j) * (1-X)^2 * hr

/-- Both the upper bound on pole order and the highest coefficient,
in arbitrary multiplicity, as an identity in formal power series. -/
theorem numerator (i j : ℕ) :
    ∃ P : Polynomial K, (1-X)^(i+j+1) * pair i j = (P : K⟦X⟧) ∧
      P.eval 1 = ((i+j).choose i : K) := by
  induction i with
  | zero =>
    refine ⟨1, ?_, by simp⟩
    have he : (pair 0 j : K⟦X⟧) = (mk 1)^(j+1) := by
      ext n
      simp [coeff_pair]
    rw [zero_add,he,← mul_pow,mul_comm (1-X : K⟦X⟧),mk_one_mul_one_sub_eq_one]
    simp
  | succ i ih =>
    obtain ⟨P,h,hp⟩ := ih
    let Y : Polynomial K := Polynomial.X
    let Q := (1-Y) * (Polynomial.C ((i+1 : ℕ) : K) * P + Y * Polynomial.derivative P) +
      Y * Polynomial.C ((i+j+1 : ℕ) : K) * P
    have hn : ((i+1 : ℕ) : K) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero i
    refine ⟨Polynomial.C (((i+1 : ℕ) : K)⁻¹) * Q, ?_, ?_⟩
    · have hh : ((i+1 : ℕ) : K⟦X⟧) * ((1-X)^(i+1+j+1) * pair (i+1) j) =
          (Q : K⟦X⟧) := by
        rw [numerator_step i j P h, derivative_coe]
        simp only [Q, Y, Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_C,
          Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_X]
        rw [map_natCast, map_natCast]
      rw [Polynomial.coe_mul, Polynomial.coe_C, ← hh, ← mul_assoc, ← map_natCast C,
        ← map_mul, inv_mul_cancel₀ hn, map_one, one_mul]
    · simp only [Q, Y, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub,
        Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul,
        zero_add, one_mul, hp]
      apply mul_left_cancel₀ hn
      rw [← mul_assoc, mul_inv_cancel₀ hn, one_mul, mul_comm (((i+1 : ℕ) : K)),
        show i+1+j = i+j+1 by omega]
      exact_mod_cast Nat.add_one_mul_choose_eq (i+j) i

theorem inverse_moment (n : ℕ) :
    ∃ P : Polynomial K, (1-X)^(2*n+1) * pair n n = (P : K⟦X⟧) ∧
      P.eval 1 = (lead (n+1) : K) := by
  simpa [lead, two_mul] using numerator (K := K) n n

/-- The shift on a marked pair is V + Bτ. No division by B or V. -/
theorem shift_coeff {R : Type*} [CommRing R] (V B : R) (m k : ℕ) :
    coeff k ((C V + C B * X)^m) = B^k * (V^(m-k) * (m.choose k : R)) := by
  have hc : rescale B (C V) = C V := by
    ext i
    cases i <;> simp
  have hp := coeff_rescale (((Polynomial.X + Polynomial.C V)^m : Polynomial R) : R⟦X⟧) B k
  rw [Polynomial.coeff_coe, Polynomial.coeff_X_add_C_pow, Polynomial.coe_pow, Polynomial.coe_add,
    Polynomial.coe_X, Polynomial.coe_C, map_pow, map_add, hc, rescale_X, add_comm] at hp
  exact hp

/-- The j-th logarithm power with the two ray moments replaced by
their highest pole terms. X here stands for the local coordinate τ. -/
def logTerm (j n : ℕ) (V B : K) :=
  (lead j : K)^2 / (j : K) * coeff (4*j-2*n) ((C V + C B * X)^(2*j))

theorem term_zero {j n : ℕ} (h : n < j) (V B : K) : logTerm j n V B = 0 := by
  rw [logTerm, shift_coeff, Nat.choose_eq_zero_of_lt (by omega : 2*j < 4*j-2*n)]
  simp

/-- The pair's initial form agrees with coefficient extraction before
reduction, including when the logarithm denominator is a multiple of three. -/
theorem twoForm_log {n : ℕ} (hn : 0 < n) (V B : K) :
    twoForm n V B = -(∑ j ∈ Finset.range (n+1), if n ≤ 2*j then logTerm j n V B else 0) := by
  unfold twoForm
  congr 1
  refine Finset.sum_congr rfl ?_
  intro j hj
  rw [Finset.mem_range] at hj
  split
  next h =>
    have hjp : 0 < j := by omega
    have hj' : (j : K) ≠ 0 := by exact_mod_cast hjp.ne'
    rw [logTerm, shift_coeff, show 2*j-(4*j-2*n)=2*n-2*j by omega]
    have hc : (j : K) * (pairCoeff n j : K) =
        (lead j : K)^2 * ((2*j).choose (4*j-2*n) : K) := by
      exact_mod_cast pairCoeff_clear n j hjp
    field_simp
    linear_combination V^(2*n-2*j) * B^(4*j-2*n) * hc
  next => rfl

theorem oneForm_log {n : ℕ} (hn : 0 < n) (D e : K) :
    oneForm n D e = (-1 : K)^(n+1) * (lead n : K) * partner n D e / (n : K) := by
  have hn' : (n : K) ≠ 0 := by exact_mod_cast hn.ne'
  rw [eq_div_iff hn', mul_comm]
  exact oneForm_clear n hn D e

end Turns.Reversal.Straight.Axis
