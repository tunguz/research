import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Tactic.Ring

/-!
# Constant terms for signed straight runs on one axis

Work in formal power series in the length variable, with Laurent polynomial
coefficients tracking displacement.  The coefficient ring can be arbitrary.
-/

noncomputable section

namespace Turns.Axis

open PowerSeries
open LaurentPolynomial (T)
open Finset

variable {R : Type*} [CommRing R]

/-- A nonempty run of length `n` carries the straight weight `a ^ (n - 1)`. -/
def run (a : R) : R⟦X⟧ := X * rescale a (mk 1)

theorem run_mul_denominator (a : R) :
    run a * (1 - C a * X) = X := by
  have h := congrArg (rescale a) (mk_one_mul_one_sub_eq_one R)
  rw [map_mul, map_sub, map_one, rescale_X] at h
  rw [run, mul_assoc, h, mul_one]

theorem coeff_run_pow (a : R) {r j : ℕ} (hr : 0 < r) (hj : 0 < j) :
    coeff j (run a ^ r) = a ^ (j - r) * (j - 1).choose (r - 1) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  rw [run, mul_pow, coeff_X_pow_mul', ← map_pow, mk_one_pow_eq_mk_choose_add]
  split_ifs with h
  · rw [coeff_rescale, coeff_mk, show d + (j - (d + 1)) = j - 1 by omega]
    simp
  · rw [Nat.choose_eq_zero_of_lt (show j - 1 < d + 1 - 1 by omega), Nat.cast_zero, mul_zero]

/-- Substitute `X z^i` for the length variable. -/
def ray (i : ℤ) : R⟦X⟧ →+* PowerSeries (LaurentPolynomial R) :=
  (rescale (T i)).comp (PowerSeries.map LaurentPolynomial.C)

theorem coeff_ray (i : ℤ) (f : R⟦X⟧) (n : ℕ) :
    coeff n (ray i f) = LaurentPolynomial.C (coeff n f) * T (n * i) := by
  rw [ray, RingHom.comp_apply, coeff_rescale, coeff_map, LaurentPolynomial.T_pow, mul_comm]

theorem ray_C (i : ℤ) (a : R) :
    ray i (C a) = C (LaurentPolynomial.C a) := by
  ext1 n
  rw [coeff_ray, coeff_C, coeff_C]
  split_ifs with h <;> simp [h]

theorem ray_X (i : ℤ) : ray i (X : R⟦X⟧) = C (T i) * X := by
  rw [ray, RingHom.comp_apply, map_X, rescale_X]

/-- Each signed ray indeed has denominator `1 - a X z^i`. -/
theorem ray_run_mul_denominator (a : R) (i : ℤ) :
    ray i (run a) * (1 - C (LaurentPolynomial.C a * T i) * X) = C (T i) * X := by
  have h := congrArg (ray i) (run_mul_denominator a)
  rwa [map_mul, map_sub, map_one, map_mul, ray_C, ray_X, ← mul_assoc, ← map_mul] at h

/-- Extract the zero-displacement term at order `n`. -/
def ctCoeff (n : ℕ) (f : PowerSeries (LaurentPolynomial R)) : R :=
  (coeff n f).coeff 0

theorem ctCoeff_sum {ι : Type*} (n : ℕ) (s : Finset ι)
    (f : ι → PowerSeries (LaurentPolynomial R)) :
    ctCoeff n (∑ i ∈ s, f i) = ∑ i ∈ s, ctCoeff n (f i) := by
  simp only [ctCoeff, map_sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]

private theorem ray_product (f g : R⟦X⟧) (n m : ℕ) :
    (coeff n (ray 1 f) * coeff m (ray (-1) g)).coeff 0 =
      if n = m then coeff n f * coeff m g else 0 := by
  rw [coeff_ray, coeff_ray, mul_mul_mul_comm, ← map_mul, ← LaurentPolynomial.T_add,
      ← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  simp [← sub_eq_add_neg, sub_eq_zero]

/-- In even degree, the two signs must each contribute exactly half the length. -/
theorem ctCoeff_even_rays (f g : R⟦X⟧) (j : ℕ) :
    ctCoeff (2 * j) (ray 1 f * ray (-1) g) = coeff j f * coeff j g := by
  simp only [ctCoeff, coeff_mul, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
    ray_product]
  rw [sum_eq_single_of_mem (j,j) (by rw [mem_antidiagonal]; dsimp; omega)]
  · simp
  · rintro ⟨n, m⟩ h hne
    rw [mem_antidiagonal] at h
    simp only [ne_eq, Prod.mk.injEq] at hne
    exact ite_eq_right (show n ≠ m by dsimp at h; omega)

theorem ctCoeff_odd_rays (f g : R⟦X⟧) (j : ℕ) :
    ctCoeff (2 * j + 1) (ray 1 f * ray (-1) g) = 0 := by
  simp only [ctCoeff, coeff_mul, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
    ray_product]
  apply sum_eq_zero
  rintro ⟨n, m⟩ h
  rw [mem_antidiagonal] at h
  exact ite_eq_right (show n ≠ m by dsimp at h; omega)

/-- The signed one-axis series
`X z / (1 - a X z) + s X z⁻¹ / (1 - a X z⁻¹)`. -/
def signedRuns (a s : R) : PowerSeries (LaurentPolynomial R) :=
  ray 1 (run a) + ray (-1) (C s * run a)

private theorem signedRuns_pow (a s : R) (k : ℕ) :
    signedRuns a s ^ k =
      ∑ r ∈ range (k + 1), ray 1 (run a ^ r) *
        ray (-1) ((C s * run a) ^ (k - r) * (k.choose r : R⟦X⟧)) := by
  simp only [signedRuns, add_pow, map_mul, map_pow, map_natCast, mul_assoc]

theorem ctCoeff_signedRuns_pow_odd (a s : R) (k j : ℕ) :
    ctCoeff (2 * j + 1) (signedRuns a s ^ k) = 0 := by
  rw [signedRuns_pow, ctCoeff_sum]
  exact sum_eq_zero fun _ _ => ctCoeff_odd_rays _ _ _

private theorem signedRuns_even_expansion (a s : R) (k j : ℕ) :
    ctCoeff (2 * j) (signedRuns a s ^ k) =
      ∑ r ∈ range (k + 1), coeff j (run a ^ r) *
        (s ^ (k - r) * coeff j (run a ^ (k - r)) * k.choose r) := by
  rw [signedRuns_pow, ctCoeff_sum]
  apply sum_congr rfl
  intro r _
  rw [ctCoeff_even_rays, coeff_mul_natCast, mul_pow, ← map_pow, coeff_C_mul]

/-- The constant term for `k` runs at length `2j`, as in the axis-pair calculation.
No unit assumptions on the straight weight or on the sign are needed. -/
theorem ctCoeff_signedRuns_pow (a s : R) (k : ℕ) {j : ℕ} (hj : 0 < j) :
    ctCoeff (2 * j) (signedRuns a s ^ k) =
      a ^ (2 * j - k) * ∑ r ∈ Ico 1 k, s ^ (k - r) * k.choose r *
        (j - 1).choose (r - 1) * (j - 1).choose (k - r - 1) := by
  rw [signedRuns_even_expansion, Finset.mul_sum]
  have sub : Ico 1 k ⊆ range (k + 1) := by
    intro r hr
    exact mem_range.mpr ((mem_Ico.mp hr).2.trans (Nat.lt_succ_self k))
  rw [← sum_subset sub]
  · apply sum_congr rfl
    intro r hr
    obtain ⟨hpos, hlt⟩ := mem_Ico.mp hr
    rw [coeff_run_pow a hpos hj, coeff_run_pow a (Nat.sub_pos_of_lt hlt) hj]
    by_cases hrj : r ≤ j
    · by_cases hneg : k - r ≤ j
      · rw [show 2 * j - k = (j - r) + (j - (k - r)) by omega, pow_add]
        ring
      · rw [Nat.choose_eq_zero_of_lt (show j - 1 < k - r - 1 by omega)]
        simp
    · rw [Nat.choose_eq_zero_of_lt (show j - 1 < r - 1 by omega)]
      simp
  · intro r hr hout
    rw [mem_range] at hr
    rw [mem_Ico] at hout
    rcases (show r = 0 ∨ r = k by omega) with h | h <;> simp [h, coeff_one, hj.ne']

theorem ctCoeff_signedRuns_pow_zero (a s : R) (k : ℕ) :
    ctCoeff 0 (signedRuns a s ^ k) = if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · simp [ctCoeff, hk]
  have h : constantCoeff (signedRuns a s) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, signedRuns, map_add, coeff_ray, coeff_ray]
    simp [run]
  rw [ctCoeff, coeff_zero_eq_constantCoeff_apply, map_pow, h, zero_pow hk]
  simp [hk]

theorem ctCoeff_signedRuns_pow_short (a s : R) {k j : ℕ}
    (h : 2 * j < k) : ctCoeff (2 * j) (signedRuns a s ^ k) = 0 := by
  rcases Nat.eq_zero_or_pos j with hzero | hj
  · rw [hzero, mul_zero, ctCoeff_signedRuns_pow_zero, ite_eq_right (by omega)]
  rw [ctCoeff_signedRuns_pow a s k hj, sum_eq_zero, mul_zero]
  intro r _
  rcases (show j - 1 < r - 1 ∨ j - 1 < k - r - 1 by omega) with hr | hr <;>
    simp [Nat.choose_eq_zero_of_lt hr]

theorem invert_ray (i : ℤ) (f : R⟦X⟧) :
    PowerSeries.map LaurentPolynomial.invert.toRingHom (ray i f) = ray (-i) f := by
  ext1 n
  simp [coeff_ray]

/-- Antisymmetric signs give zero constant term for every odd power. -/
theorem ctCoeff_signedRuns_antisymmetric [IsDomain R] [NeZero (2 : R)]
    (a : R) (n k : ℕ) : ctCoeff n (signedRuns a (-1) ^ (2 * k + 1)) = 0 := by
  let f := signedRuns a (-1)
  have hinv : PowerSeries.map LaurentPolynomial.invert.toRingHom f = -f := by
    simp only [f, signedRuns, map_neg, map_one, neg_one_mul, map_add, invert_ray, neg_neg]
    ring
  have h := congrArg (fun p => ctCoeff n (p ^ (2 * k + 1))) hinv
  change ctCoeff n (PowerSeries.map LaurentPolynomial.invert.toRingHom f ^ _) = _ at h
  rw [← map_pow, (show Odd (2 * k + 1) from ⟨k, rfl⟩).neg_pow] at h
  simp [ctCoeff, -map_pow] at h
  exact (mul_eq_zero.mp ((two_mul _).trans (eq_neg_iff_add_eq_zero.mp h))).resolve_left
    (NeZero.ne _)

end Turns.Axis
