import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.RingTheory.PowerSeries.Log

/-!
# The single-circuit logarithm at a pole

The coefficient field may be larger than the rationals. Its subring of integers
only enters through its intersection with the rationals, and reduction to one
is expressed by writing the lifted norm as `1 + p * E` with integral `E`.
-/

open Finset PowerSeries

namespace Turns.Circuit

noncomputable section

variable {ι : Type*} {p : ℕ}

section Arithmetic

variable [hp : Fact p.Prime]

private theorem factorial_prod_ne_zero (s : Finset ι) (a : ι → ℕ) :
    ∏ i ∈ s, (a i).factorial ≠ 0 :=
  prod_ne_zero_iff.mpr fun _ _ => Nat.factorial_ne_zero _

/-- Stripping the multiples of `p` in every factor of a product of factorials. -/
theorem multiplicity_factorial_prod (s : Finset ι) (a : ι → ℕ) :
    multiplicity p (∏ i ∈ s, (p * a i).factorial) =
      multiplicity p (∏ i ∈ s, (a i).factorial) + ∑ i ∈ s, a i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi, prod_insert hi, sum_insert hi,
      Nat.multiplicity_mul (Nat.factorial_ne_zero _) (factorial_prod_ne_zero s (fun i => p * a i)),
      Nat.multiplicity_mul (Nat.factorial_ne_zero _) (factorial_prod_ne_zero s a),
      multiplicity_factorial_mul, ih]
    omega

/-- Legendre's factorial recurrence cancels between the numerator and the
denominator of a multinomial when every multiplicity is multiplied by `p`. -/
theorem multiplicity_multinomial (s : Finset ι) (a : ι → ℕ) :
    multiplicity p (Nat.multinomial s (fun i => p * a i)) =
      multiplicity p (Nat.multinomial s a) := by
  have aux (b : ι → ℕ) :=
    congrArg (multiplicity p) (Nat.multinomial_spec s b)
  have h₁ := aux a
  have h₂ := aux (fun i => p * a i)
  rw [Nat.multiplicity_mul (factorial_prod_ne_zero _ _)
    (Nat.multinomial_pos _ _).ne'] at h₁ h₂
  rw [← mul_sum, multiplicity_factorial_mul, multiplicity_factorial_prod] at h₂
  omega

variable [Fintype ι]

/-- The rational factor `Bₖ = multinomial(k a) / h`, where `h = ∑ aᵢ`. -/
def B (a : ι → ℕ) (k : ℕ) : ℚ :=
  (Nat.multinomial univ (fun i => k * a i) : ℚ) / (∑ i, a i : ℕ)

omit hp in
theorem height_ne_zero {a : ι → ℕ} (ha : a ≠ 0) : ∑ i, a i ≠ 0 := by
  intro h
  exact ha (funext fun i => sum_eq_zero_iff.mp h i (mem_univ i))

omit hp in
theorem B_ne_zero {a : ι → ℕ} (ha : a ≠ 0) (k : ℕ) : B a k ≠ 0 :=
  div_ne_zero (Nat.cast_ne_zero.mpr (Nat.multinomial_pos _ _).ne')
    (Nat.cast_ne_zero.mpr (height_ne_zero ha))

/-- The order formula used also in the zero-scale test. -/
theorem valuation_B {a : ι → ℕ} (ha : a ≠ 0) (k : ℕ) :
    padicValRat p (B a k) =
      (multiplicity p (Nat.multinomial univ (fun i => k * a i)) : ℤ) -
      multiplicity p (∑ i, a i) := by
  rw [B, padicValRat.div (Nat.cast_ne_zero.mpr (Nat.multinomial_pos _ _).ne')
    (Nat.cast_ne_zero.mpr (height_ne_zero ha)), padicValRat.of_nat, padicValRat.of_nat]

/-- The order of `Bₙ` is unchanged along the entire tower `pʲ n`. -/
theorem valuation_B_pow_mul {a : ι → ℕ} (ha : a ≠ 0) (j n : ℕ) :
    padicValRat p (B a (p ^ j * n)) = padicValRat p (B a n) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', mul_assoc]
    refine Eq.trans ?_ ih
    rw [valuation_B ha, valuation_B ha]
    simp only [mul_assoc]
    exact congrArg (fun z : ℕ => (z : ℤ) - multiplicity p (∑ i, a i))
      (multiplicity_multinomial univ (fun i => p ^ j * (n * a i)))

/-- The logarithmic denominator contributes exactly `-j` at `k = pʲ`. -/
theorem valuation_B_div_pow {a : ι → ℕ} (ha : a ≠ 0) (j : ℕ) :
    padicValRat p (B a (p ^ j) / ((p ^ j : ℕ) : ℚ)) =
      padicValRat p (B a 1) - j := by
  have h := valuation_B_pow_mul (p := p) ha j 1
  rw [mul_one] at h
  rw [padicValRat.div (B_ne_zero ha _)
      (Nat.cast_ne_zero.mpr (pow_ne_zero _ hp.out.ne_zero)), h,
    padicValRat.of_nat, Nat.multiplicity_prime_pow]

end Arithmetic

section Integrality

variable {K : Type*} [Field K] [Algebra ℚ K] [hp : Fact p.Prime]

/-- The only local-field hypothesis needed here. -/
def IntegralAt (p : ℕ) (O : Subring K) : Prop :=
  ∀ q : ℚ, algebraMap ℚ K q ∈ O ↔ 0 ≤ padicValRat p q

/-- Coefficientwise reduction modulo the principal ideal `pO`, with
constant coefficient fixed to be exactly one before reduction. -/
def OneMod (p : ℕ) (O : Subring K) (N : K⟦X⟧) : Prop :=
  constantCoeff N = 1 ∧ ∃ E : PowerSeries O, N - 1 = C (p : K) * E.map O.subtype

/-- The elementary denominator estimate, including the case `p = 2`. -/
theorem log_term_integral {k : ℕ} (hk : k ≠ 0) :
    0 ≤ padicValRat p (((-1 : ℚ) ^ (k + 1) / k) * (p : ℚ) ^ k / p) := by
  have hp' : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hs : (-1 : ℚ) ^ (k + 1) ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  have hk' : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  have h : 2 * multiplicity p k ≤ k :=
    (Nat.mul_le_mul_right _ hp.out.two_le).trans mul_multiplicity_le
  rw [padicValRat.div (mul_ne_zero (div_ne_zero hs hk') (pow_ne_zero _ hp')) hp',
    padicValRat.mul (div_ne_zero hs hk') (pow_ne_zero _ hp'),
    padicValRat.div hs hk', padicValRat.pow, padicValRat.neg, padicValRat.one,
    padicValRat.of_nat, padicValRat.pow, padicValRat.self hp.out.one_lt, mul_zero, mul_one]
  omega

/-- Every coefficient of the logarithm of a series reducing to 1 lies in `pO`. -/
theorem logOf_oneMod {O : Subring K} (hO : IntegralAt p O)
    {N : K⟦X⟧} (hN : OneMod p O N) (n : ℕ) :
    coeff n (logOf N) / (p : K) ∈ O := by
  classical
  obtain ⟨h₀, E, hE⟩ := hN
  have hs : HasSubst (N - 1) := HasSubst.of_constantCoeff_zero' (by simp [h₀])
  have hf := coeff_subst_finite' hs (PowerSeries.log K) n
  rw [logOf_eq, coeff_subst' hs, finsum_eq_sum_of_support_subset _ (s := hf.toFinset)
      (by rw [hf.coe_toFinset]), div_eq_mul_inv, sum_mul]
  apply O.sum_mem
  intro k _
  rw [smul_eq_mul, coeff_log]
  by_cases hk : k = 0
  · simp [hk]
  rw [ite_eq_right hk, hE, mul_pow, ← map_pow, ← map_pow, coeff_C_mul, coeff_map]
  have hq := (hO _).mpr (log_term_integral (p := p) hk)
  rw [map_div₀, map_mul, map_pow, map_natCast] at hq
  convert O.mul_mem hq (coeff n (E ^ k)).property using 1
  simp only [Subring.subtype_apply, div_eq_mul_inv]
  ring


/-- A logarithmic coefficient of the form `-(Bₖ/k)cᵏ`, with `c` a unit,
cannot belong to `pO` at all the indices `k = pʲ`. In fact the single
exponent `j = max(0, vₚ(B₁))` already contradicts divisibility. -/
theorem single_circuit_obstruction [Fintype ι] {a : ι → ℕ} (ha : a ≠ 0)
    {O : Subring K} (hO : IntegralAt p O) {c : K} (hc : c ≠ 0) (hi : c⁻¹ ∈ O)
    {N : K⟦X⟧} (hN : OneMod p O N) (D : ℕ)
    (hlog : ∀ j : ℕ, coeff (p ^ j * D) (logOf N) =
      -algebraMap ℚ K (B a (p ^ j) / ((p ^ j : ℕ) : ℚ)) * c ^ (p ^ j)) :
    False := by
  let j := (padicValRat p (B a 1)).toNat
  let q := B a (p ^ j) / ((p ^ j : ℕ) : ℚ)
  have h := logOf_oneMod hO hN (p ^ j * D)
  rw [hlog] at h
  have hmem : algebraMap ℚ K (q / (p : ℚ)) ∈ O := by
    have hi' : (c ^ (p ^ j))⁻¹ ∈ O := by rw [← inv_pow]; exact O.pow_mem hi _
    have h' := O.neg_mem (O.mul_mem h hi')
    rw [div_mul_eq_mul_div, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hc),
      mul_one, neg_div, neg_neg] at h'
    rw [map_div₀, map_natCast]
    exact h'
  have hval := (hO _).mp hmem
  have hq : q ≠ 0 := div_ne_zero (B_ne_zero ha _)
    (Nat.cast_ne_zero.mpr (pow_ne_zero _ hp.out.ne_zero))
  rw [padicValRat.div hq (Nat.cast_ne_zero.mpr hp.out.ne_zero),
    padicValRat.self hp.out.one_lt] at hval
  unfold q at hval
  rw [valuation_B_div_pow ha] at hval
  have hj : padicValRat p (B a 1) ≤ (j : ℤ) := Int.self_le_toNat _
  omega

end Integrality

end

end Turns.Circuit
