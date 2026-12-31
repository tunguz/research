import Turns.SeedSeries
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.RingTheory.PowerSeries.Derivative

/-! # The exponential recurrence and formal power series

The finite product rule needs the two recurrences only up to the requested
degree. In particular, multiplying two jets requires no higher coefficients.
-/

namespace Turns.Seed

open Finset PowerSeries

/-- The finite convolution computes an ordinary power-series coefficient. -/
theorem conv_coeff (A B : PowerSeries ℤ) (n : ℕ) :
    conv (fun k => coeff k A) (fun k => coeff k B) n = coeff n (A * B) := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rfl

theorem mk_conv (a b : ℕ → ℤ) : mk (conv a b) = mk a * mk b := by
  apply PowerSeries.ext
  intro n
  rw [coeff_mk, ← conv_coeff]
  simp only [coeff_mk]

/-- The formal logarithmic derivative identity yields the finite recurrence
for every truncation. -/
theorem expJet_of_deriv {V A : PowerSeries ℤ} (ha : constantCoeff A = 1)
    (hv : V * A = X * derivative A) (N : ℕ) :
    ExpJet (fun k => coeff k V) (fun k => coeff k A) N := by
  refine ⟨(coeff_zero_eq_constantCoeff_apply A).trans ha, fun n _ => ?_⟩
  rw [conv_coeff, hv]
  cases n with
  | zero => simp [coeff_zero_eq_constantCoeff_apply]
  | succ n => rw [coeff_succ_X_mul, coeff_derivative, Nat.cast_succ, mul_comm]

private theorem product_rhs (d e a b : ℕ → ℤ) (n : ℕ) :
    conv (fun k => d k + e k) (conv a b) n =
      conv (conv d a) b n + conv a (conv e b) n := by
  have hab : mk (fun k => d k + e k) = mk d + mk e := by
    apply PowerSeries.ext
    intro k
    simp only [coeff_mk, map_add]
  have h : mk (conv (fun k => d k + e k) (conv a b)) =
      mk (conv (conv d a) b) + mk (conv a (conv e b)) := by
    simp only [mk_conv, hab, add_mul, mul_assoc]
    rw [mul_left_comm (mk e) (mk a)]
  simpa only [map_add, coeff_mk] using congrArg (coeff n) h

/-- Logarithmic derivatives add under multiplication, already at the level
of truncated jets. -/
theorem ExpJet.product {d e a b : ℕ → ℤ} {N : ℕ} (ha : ExpJet d a N)
    (hb : ExpJet e b N) : ExpJet (fun n => d n + e n) (conv a b) N := by
  refine ⟨by simp [conv, ha.1, hb.1], fun n hn => ?_⟩
  rw [product_rhs]
  rw [conv, conv, conv]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkn : k ≤ n := Nat.le_of_lt_succ (mem_range.mp hk)
  rw [← ha.2 k (hkn.trans hn), ← hb.2 (n - k) ((Nat.sub_le _ _).trans hn),
    mul_left_comm (a k) ((n - k : ℕ) : ℤ), mul_assoc, ← add_mul,
    ← Nat.cast_add, Nat.add_sub_of_le hkn]

end Turns.Seed
