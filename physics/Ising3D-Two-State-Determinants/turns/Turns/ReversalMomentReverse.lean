import Turns.ReversalMomentEstimate
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Reversal of the quadratic root

The reflection bound is exactly two per factor even if the top
coefficient is zero. This keeps the identity valid under every
specialization, including repeated and degenerate roots.
-/

noncomputable section
namespace Turns.ReversalMoment
open Polynomial

variable {R S : Type*} [CommRing R] [CommRing S]

private theorem degree_bound (A : Root R) (j : ℕ) : (A.polynomial^j).natDegree ≤ 2*j := by
  rw [Nat.mul_comm]
  apply natDegree_pow_le_of_le
  apply natDegree_add_le_of_degree_le
  · apply natDegree_add_le_of_degree_le
    · exact (natDegree_C_mul_le _ _).trans
        ((natDegree_pow_le_of_le 2 natDegree_X_le).trans (by decide))
    · exact (natDegree_C_mul_le _ _).trans (natDegree_X_le.trans (by decide))
  · simp

private theorem reflect_two (A : Root R) :
    reflect 2 A.polynomial = C A.a₀ * X^2 + C A.a₁ * X + C A.a₂ := by
  have h : reflect 2 (C A.a₁ * X) = C A.a₁ * X := by
    simpa using (reflect_C_mul_X_pow 2 1 (c := A.a₁))
  rw [Root.polynomial,reflect_add,reflect_add,reflect_C_mul_X_pow,reflect_C,h,
    revAt_le (le_refl 2),Nat.sub_self,pow_zero,mul_one]
  ring

private theorem reflect_power (A : Root R) (j : ℕ) :
    reflect (2*j) (A.polynomial^j) = (C A.a₀*X^2 + C A.a₁*X + C A.a₂)^j := by
  induction j with
  | zero =>
    rw [pow_zero,pow_zero,mul_zero,← C_1,reflect_C,pow_zero,mul_one]
  | succ j ih =>
    have hh : A.polynomial.natDegree ≤ 2 := by simpa using degree_bound A 1
    rw [Nat.mul_succ,pow_succ,pow_succ,reflect_mul _ _ (degree_bound A j) hh,ih,reflect_two]

theorem Root.reverse_coeff (A : Root R) (d j : ℕ) (hd : d ≤ 2*j) :
    ((C A.a₀ * X^2 + C A.a₁ * X + C A.a₂)^j).coeff d = (A.polynomial^j).coeff (2*j-d) := by
  rw [← reflect_power,coeff_reflect,revAt_le hd]

theorem Root.reverse_coeff_zero (A : Root R) (d j : ℕ) (hd : 2*j < d) :
    ((C A.a₀ * X^2 + C A.a₁ * X + C A.a₂)^j).coeff d = 0 := by
  rw [← reflect_power,coeff_reflect,revAt_eq_self_of_lt hd]
  exact coeff_eq_zero_of_natDegree_lt ((degree_bound A j).trans_lt hd)

private theorem reverse_map (A : Root R) (f : R →+* S) (d j : ℕ) :
    PowerSeries.coeff d ((PowerSeries.C (f A.a₀) * PowerSeries.X^2 +
      PowerSeries.C (f A.a₁) * PowerSeries.X + PowerSeries.C (f A.a₂))^j) =
    f (((C A.a₀ * X^2 + C A.a₁ * X + C A.a₂)^j).coeff d) := by
  rw [← Polynomial.coeff_map, ← Polynomial.coeff_coe]
  simp only [Polynomial.map_pow,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,
    Polynomial.map_X,Polynomial.coe_pow,Polynomial.coe_add,Polynomial.coe_mul,
    Polynomial.coe_C,Polynomial.coe_X]

theorem Root.reverse_map_coeff (A : Root R) (f : R →+* S) (d j : ℕ) (hd : d ≤ 2*j) :
    PowerSeries.coeff d ((PowerSeries.C (f A.a₀) * PowerSeries.X^2 +
      PowerSeries.C (f A.a₁) * PowerSeries.X + PowerSeries.C (f A.a₂))^j) =
    f ((A.polynomial^j).coeff (2*j-d)) := by
  rw [reverse_map,A.reverse_coeff d j hd]

theorem Root.reverse_map_coeff_zero (A : Root R) (f : R →+* S) (d j : ℕ) (hd : 2*j < d) :
    PowerSeries.coeff d ((PowerSeries.C (f A.a₀) * PowerSeries.X^2 +
      PowerSeries.C (f A.a₁) * PowerSeries.X + PowerSeries.C (f A.a₂))^j) = 0 := by
  rw [reverse_map,A.reverse_coeff_zero d j hd,map_zero]

end Turns.ReversalMoment
