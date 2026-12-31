import Turns.EulerFactor
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.Divisors
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.Ring

/-!
# Euler congruences for the pressure

We represent the logarithmic derivative by the identity `V * A = X * derivative A`.
It makes sense over the integers and needs no formal logarithm or division in a field.
For every integral unit with constant term one, successive removal of powers of
`1 - X ^ d` constructs all the Euler exponents. The divisibility argument and
specialization to the sequence of degrees `4 * 3 ^ r` then involve only integers.
-/

namespace Turns.Euler

open PowerSeries Finset
noncomputable section

/-- Ghost components of an Euler product with integer exponents `u d`. -/
def ghost (u : ℕ → ℤ) (n : ℕ) : ℤ := ∑ d ∈ n.divisors, d * u d

/-- A new divisor of `p*n` contains the entire additional prime power. -/
theorem new_divisor {p n d : ℕ} (hp : p.Prime) (hn : n ≠ 0)
    (hd : d ∣ p * n) (hold : ¬ d ∣ n) :
    p ^ (n.factorization p + 1) ∣ d := by
  have hd0 : d ≠ 0 := ne_zero_of_dvd_ne_zero (mul_ne_zero hp.ne_zero hn) hd
  rw [hp.pow_dvd_iff_le_factorization hd0]
  by_contra! h
  apply hold
  rw [← Nat.factorization_le_iff_dvd hd0 hn, Finsupp.le_def]
  intro q
  by_cases hq : q = p
  · subst q
    omega
  have hle := (Nat.factorization_le_iff_dvd hd0 (mul_ne_zero hp.ne_zero hn)).mpr hd q
  rw [Nat.factorization_mul hp.ne_zero hn, Finsupp.add_apply,
    hp.factorization, Finsupp.single_apply, ite_eq_right (Ne.symm hq), zero_add] at hle
  exact hle

/-- The all-prime ghost congruence with exponent `v_p(n)+1`. -/
theorem ghost_congruence (u : ℕ → ℤ) {p : ℕ} (hp : p.Prime) (n : ℕ) (hn : 0 < n) :
    (p : ℤ) ^ (n.factorization p + 1) ∣ ghost u (p * n) - ghost u n := by
  have hs := Nat.divisors_subset_of_dvd (mul_ne_zero hp.ne_zero hn.ne') (dvd_mul_left n p)
  unfold ghost
  rw [← sum_sdiff_eq_sub hs]
  apply dvd_sum
  intro d hd
  obtain ⟨hnew, hold⟩ := mem_sdiff.mp hd
  have hdn : ¬ d ∣ n := fun h => hold (Nat.mem_divisors.mpr ⟨h, hn.ne'⟩)
  apply dvd_mul_of_dvd_left
  rw [← Int.natCast_pow, Int.natCast_dvd_natCast]
  exact new_divisor hp hn.ne' (Nat.dvd_of_mem_divisors hnew) hdn

/-- The two pressure values initiate the 3-adic induction. The first step
uses the value at 12, since the congruence at 4 alone only gives modulus 3. -/
theorem pressure_three {V : ℕ → ℤ}
    (hc : ∀ n : ℕ, 0 < n → (3 : ℤ) ^ (n.factorization 3 + 1) ∣ V (3 * n) - V n)
    (h4 : V 4 = 12) (h12 : V 12 = 12 * 24044) (r : ℕ) :
    (3 : ℤ) ∣ V (4 * 3 ^ r) ∧ ¬(9 : ℤ) ∣ V (4 * 3 ^ r) := by
  induction r with
  | zero => rw [pow_zero, mul_one, h4]; decide
  | succ r ih =>
    cases r with
    | zero => rw [pow_one, show 4 * 3 = 12 from rfl, h12]; decide
    | succ r =>
      let n := 4 * 3 ^ (r + 1)
      have hn : 0 < n := Nat.mul_pos (by decide) (pow_pos (by decide) _)
      have hd : 3 ∣ n := dvd_mul_of_dvd_right (dvd_pow_self _ (Nat.succ_ne_zero _)) _
      have hle := Nat.prime_three.factorization_pos_of_dvd hn.ne' hd
      have h9 : (9 : ℤ) ∣ V (3 * n) - V n :=
        dvd_trans (pow_dvd_pow 3 (show 2 ≤ n.factorization 3 + 1 by omega)) (hc n hn)
      rw [show 4 * 3 ^ (r + 1 + 1) = 3 * n by unfold n; rw [pow_succ _ (r + 1)]; ring]
      change (3 : ℤ) ∣ V n ∧ ¬(9 : ℤ) ∣ V n at ih
      omega

/-! ## Construction of the Euler exponents -/

private def Realized (V : PowerSeries ℤ) : Prop :=
  ∃ A : PowerSeries ℤ, constantCoeff A = 1 ∧ V * A = X * derivative A

private theorem Realized.add {V W : PowerSeries ℤ} (hv : Realized V) (hw : Realized W) :
    Realized (V + W) := by
  obtain ⟨A, hA, he⟩ := hv
  obtain ⟨B, hB, hf⟩ := hw
  refine ⟨A * B, by rw [map_mul, hA, hB, one_mul], ?_⟩
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  calc
    _ = V * A * B + W * B * A := by ring
    _ = _ := by rw [he, hf]; ring

private theorem Realized.neg {V : PowerSeries ℤ} (hv : Realized V) : Realized (-V) := by
  obtain ⟨A, ha, he⟩ := hv
  have hu : IsUnit A := isUnit_iff_constantCoeff.mpr (by rw [ha]; exact isUnit_one)
  let u := hu.unit
  change constantCoeff (u : PowerSeries ℤ) = 1 at ha
  change V * (u : PowerSeries ℤ) = X * derivative (u : PowerSeries ℤ) at he
  have hinv : (u : PowerSeries ℤ) * (↑u⁻¹ : PowerSeries ℤ) = 1 := u.val_inv
  refine ⟨↑u⁻¹, ?_, ?_⟩
  · simpa only [map_mul, ha, one_mul, map_one] using congrArg constantCoeff hinv
  · rw [derivative_inv]
    calc
      _ = -(↑u⁻¹ : PowerSeries ℤ) ^ 2 * (V * ↑u) := by
        rw [show -(↑u⁻¹ : PowerSeries ℤ) ^ 2 * (V * ↑u) =
          -V * ↑u⁻¹ * (↑u * ↑u⁻¹) by ring, hinv, mul_one]
      _ = _ := by rw [he]; ring

private theorem Realized.int_mul {V : PowerSeries ℤ} (hv : Realized V) (z : ℤ) :
    Realized (C z * V) := by
  induction z using Int.induction_on with
  | zero =>
    exact ⟨1, map_one _, by rw [map_zero, zero_mul, zero_mul, derivative_one, mul_zero]⟩
  | succ i ih => rw [map_add, add_mul, map_one, one_mul]; exact ih.add hv
  | pred i ih => rw [map_sub, sub_mul, map_one, one_mul, sub_eq_add_neg]; exact ih.add hv.neg

/-- If earlier ghost entries are zero the coefficient identity at `d` reduces
to `V_d = d A_d`. In particular the next Euler exponent is an integer. -/
private theorem Realized.leading {V : PowerSeries ℤ} (hv : Realized V) {d : ℕ}
    (hz : ∀ i < d, coeff i V = 0) : (d : ℤ) ∣ coeff d V := by
  obtain ⟨A, ha, he⟩ := hv
  have h := congrArg (coeff d) he
  rw [coeff_mul, sum_eq_single (d, 0)] at h
  · simp only [coeff_zero_eq_constantCoeff_apply, ha, mul_one] at h
    rw [h]
    cases d with
    | zero => simp
    | succ d => rw [coeff_succ_X_mul, coeff_derivative, Nat.cast_succ]; exact dvd_mul_left _ _
  · rintro ⟨i, j⟩ hij hne
    rw [mem_antidiagonal] at hij
    simp only [ne_eq, Prod.mk.injEq] at hne
    change i + j = d at hij
    exact mul_eq_zero_of_left (hz i (by omega)) _
  · simp

private def peel (V : PowerSeries ℤ) : ℕ → PowerSeries ℤ
  | 0 => V
  | d + 1 => peel V d - C (coeff d (peel V d) / (d : ℤ)) * factorGhost d 1

/-- Integer exponents of the factors `(1-X^d)^(-u_d)`. The value at zero
is a dummy entry and never appears in a divisor sum. -/
def exponents (V : PowerSeries ℤ) (d : ℕ) : ℤ := coeff d (peel V d) / (d : ℤ)

private theorem peel_succ (V : PowerSeries ℤ) (d : ℕ) :
    peel V (d + 1) = peel V d - C (exponents V d) * factorGhost d 1 := rfl

private theorem peel_invariant {V : PowerSeries ℤ} (hv : Realized V) (d : ℕ) :
    Realized (peel V d) ∧ ∀ i < d, coeff i (peel V d) = 0 := by
  induction d with
  | zero => exact ⟨hv, by simp⟩
  | succ d ih =>
    rw [peel_succ]
    have hd := ih.1.leading ih.2
    constructor
    · by_cases h : d = 0
      · subst d
        simp only [exponents, Nat.cast_zero, Int.ediv_zero, map_zero, zero_mul, sub_zero]
        exact ih.1
      · have hf : Realized (-factorGhost d (1 : ℤ)) :=
          ⟨_, by simp [zero_pow h], factorGhost_mul d (Nat.pos_of_ne_zero h) 1⟩
        rw [sub_eq_add_neg, ← mul_neg]
        exact ih.1.add (hf.int_mul _)
    · intro i hi
      rw [map_sub, coeff_C_mul, coeff_factorGhost, one_pow, mul_one]
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | h
      · by_cases hi0 : i = 0
        · subst i
          simp at hd
          simp [hd]
        · rw [ite_eq_left ⟨dvd_refl _, hi0⟩, exponents, Int.ediv_mul_cancel hd, sub_self]
      · have hn : ¬(d ∣ i ∧ i ≠ 0) :=
          fun t => h.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero t.2) t.1)
        rw [ih.2 i h, ite_eq_right hn, mul_zero, sub_self]

private theorem peel_sum (V : PowerSeries ℤ) (d : ℕ) :
    peel V d = V - ∑ i ∈ range d, C (exponents V i) * factorGhost i 1 := by
  induction d with
  | zero => simp [peel]
  | succ d ih => rw [peel_succ, ih, sum_range_succ, sub_sub]

/-- Euler's divisor-sum formula over the integers. -/
theorem coeff_eq_ghost {A V : PowerSeries ℤ} (ha : constantCoeff A = 1)
    (hv : V * A = X * derivative A) (n : ℕ) : coeff n V = ghost (exponents V) n := by
  have hz := (peel_invariant (V := V) ⟨A, ha, hv⟩ (n + 1)).2 n (Nat.lt_succ_self _)
  rw [peel_sum, map_sub, map_sum, sub_eq_zero] at hz
  rw [hz, ghost]
  have hs : n.divisors ⊆ range (n + 1) := by
    intro d hd
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_dvd
      (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hd).2) (Nat.dvd_of_mem_divisors hd)))
  refine (sum_subset (f := fun d => coeff n (C (exponents V d) * factorGhost d 1)) hs ?_).symm.trans ?_
  · intro d _ hd
    rw [coeff_C_mul, coeff_factorGhost, ite_eq_right (mt Nat.mem_divisors.mpr hd), mul_zero]
  · refine sum_congr rfl fun d hd => ?_
    rw [coeff_C_mul, coeff_factorGhost, ite_eq_left (Nat.mem_divisors.mp hd), one_pow, mul_one,
      mul_comm]

/-- Congruences for any integral series with constant coefficient one. -/
theorem logDerivative_congruence {A V : PowerSeries ℤ} (ha : constantCoeff A = 1)
    (hv : V * A = X * derivative A) {p : ℕ} (hp : p.Prime) (n : ℕ) (hn : 0 < n) :
    (p : ℤ) ^ (n.factorization p + 1) ∣ coeff (p * n) V - coeff n V := by
  rw [coeff_eq_ghost ha hv, coeff_eq_ghost ha hv]
  exact ghost_congruence _ hp n hn

theorem pressure_unit {A V : PowerSeries ℤ} (ha : constantCoeff A = 1)
    (hv : V * A = X * derivative A) (h4 : coeff 4 V = 12)
    (h12 : coeff 12 V = 12 * 24044) (r : ℕ) :
    (3 : ℤ) ∣ coeff (4 * 3 ^ r) V ∧ ¬(9 : ℤ) ∣ coeff (4 * 3 ^ r) V :=
  pressure_three (V := fun i => coeff i V)
    (logDerivative_congruence ha hv Nat.prime_three) h4 h12 r

end
end Turns.Euler
