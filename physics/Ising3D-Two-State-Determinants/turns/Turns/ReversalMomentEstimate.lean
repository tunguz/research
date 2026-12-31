import Turns.Leading
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Combinatorics.Enumerative.Catalan.Basic

/-!
# Uniform estimates at the last pole

The positive scale ρ and the upper bound μ on the norms of q and J
are arbitrary. The case q = J = 0 is included by taking μ = 0.
The same exponent works for all multiples of the chosen power of three.
No bound on ramification is required.
-/

noncomputable section
namespace Turns.ReversalMoment

open Finset IsUltrametricDist Polynomial Filter

theorem dvd_desc (M h r : ℕ) (hr : h < r) :
    M ∣ (M+h).descFactorial r := by
  induction r with
  | zero => omega
  | succ r ih =>
    rw [Nat.descFactorial_succ]
    rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hr) with he | hl
    · rw [← he, Nat.add_sub_cancel]
      exact dvd_mul_right _ _
    · exact dvd_mul_of_dvd_right (ih hl) _

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

theorem norm_dvd {a b : ℕ} (h : a ∣ b) : ‖(b : K)‖ ≤ ‖(a : K)‖ := by
  obtain ⟨w, rfl⟩ := h
  rw [Nat.cast_mul, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (norm_natCast_le_one K _)

theorem factorial_bound {t M B h r : ℕ} (hM : 3^t ∣ M)
    (hr : h < r) (hr' : r ≤ 2*h+1) (hh : h < B) :
    ‖((2*B).factorial : K)‖ * ‖((M+h).choose r : K)‖ ≤ ‖(3 : K)‖^t := by
  have hd := norm_dvd (K := K) (hM.trans (dvd_desc M h r hr))
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, norm_mul,
    Nat.cast_pow, Nat.cast_ofNat, norm_pow] at hd
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)) hd
  exact norm_dvd (Nat.factorial_dvd_factorial (by omega))

/-- The same t works for every shift h, every admissible r and every multiple M. -/
theorem uniform_binomial [CharZero K] (h3 : ‖(3 : K)‖ < 1)
    {ρ μ : ℝ} (hρ : 0 < ρ) (hμ : 0 ≤ μ) (hμ' : μ < 1) :
    ∀ᶠ t : ℕ in atTop, ∀ M h r : ℕ, 3^t ∣ M → h < r → r ≤ 2*h+1 →
      ‖((M+h).choose r : K)‖ * μ^r < ρ := by
  obtain ⟨B, hB⟩ := exists_pow_lt_of_lt_one hρ hμ'
  have hfac : 0 < ‖((2*B).factorial : K)‖ :=
    norm_pos_iff.mpr (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  obtain ⟨t₀, ht₀⟩ := exists_pow_lt_of_lt_one (mul_pos hfac hρ) h3
  filter_upwards [eventually_ge_atTop t₀] with t ht M h r hM hr hrr
  rcases lt_or_ge h B with hh | hh
  · have hx : ‖((M+h).choose r : K)‖ < ρ := by
      apply lt_of_mul_lt_mul_left _ hfac.le
      exact (factorial_bound hM hr hrr hh).trans_lt
        ((pow_le_pow_of_le_one (norm_nonneg _) h3.le ht).trans_lt ht₀)
    exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ hμ hμ'.le)).trans_lt hx
  · exact (mul_le_of_le_one_left (pow_nonneg hμ r) (norm_natCast_le_one K _)).trans_lt
      ((pow_le_pow_of_le_one hμ hμ'.le (hh.trans hr.le)).trans_lt hB)

variable {R : Type*} [CommRing R]

structure Root (R : Type*) where
  a₀ : R
  a₁ : R
  a₂ : R

def Root.polynomial (A : Root R) : R[X] :=
  C A.a₂ * X^2 + C A.a₁ * X + C A.a₀

def Root.term (A : Root R) (j r u : ℕ) : R :=
  A.a₀^(j-r) * A.a₁^(r-u) * A.a₂^u

theorem Root.coeff (A : Root R) (j s : ℕ) :
    (A.polynomial^j).coeff s =
      ∑ r ∈ range (j+1), ∑ u ∈ range (r+1),
        if s = r+u then (j.choose r) • ((r.choose u) • A.term j r u) else 0 := by
  rw [polynomial, add_pow, finsetSum_coeff]
  refine sum_congr rfl ?_
  intro r _
  rw [add_pow, sum_mul, sum_mul, finsetSum_coeff]
  refine sum_congr rfl ?_
  intro u hu
  have he : r+u = 2*u+(r-u) := by have := mem_range.mp hu; omega
  rw [← coeff_C_mul_X_pow]
  congr 1
  simp only [he, term, nsmul_eq_mul, map_mul, map_pow, map_natCast, pow_add, pow_mul]
  ring_nf

/-- A positive pole k uses the coefficient s=2j-1-k. The shift h starts at zero. -/
def lowerRow (A : Root R) (L : R →+ K) (k h : ℕ) : K :=
  let j := k/2+1+h
  (catalan (j-1) : K) * L ((A.polynomial^j).coeff (2*j-(k+1)))

omit [IsUltrametricDist K] in
theorem lowerRow_explicit (A : Root R) (L : R →+ K) (k h : ℕ) :
    lowerRow A L k h =
      let j := k/2+1+h
      (catalan (j-1) : K) * ∑ r ∈ range (j+1), ∑ u ∈ range (r+1),
        if 2*j = k+1+(r+u) then
          (j.choose r : K) * ((r.choose u : K) * L (A.term j r u)) else 0 := by
  simp only [lowerRow, Root.coeff, map_sum]
  congr 1
  refine sum_congr rfl fun r _ => sum_congr rfl fun u _ => ?_
  split_ifs <;> first | omega | rw [map_nsmul, map_nsmul, nsmul_eq_mul, nsmul_eq_mul] | exact map_zero L

omit [IsUltrametricDist K] in
theorem catalan_factor [CharZero K] {j : ℕ} (hj : 0 < j) :
    (catalan (j-1) : K) = ((j-1).centralBinom : K) / j := by
  apply (eq_div_iff (Nat.cast_ne_zero.mpr hj.ne')).mpr
  rw [mul_comm, ← Nat.cast_mul]
  congr 1
  simpa [Nat.sub_add_cancel hj] using succ_mul_catalan_eq_centralBinom (j-1)

end Turns.ReversalMoment

