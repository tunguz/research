import Turns.ReversalStraightGrowthLeading
import Turns.ReversalStraightGrowthStable

/-! # Identifying the actual leading Taylor coefficient -/
noncomputable section
namespace Turns.Reversal.Straight.Infinity.Jet
open Finset
open scoped LaurentPolynomial

variable {K : Type*} [NormedField K] [CharZero K]
    {f : Exp → K[T;T⁻¹]} {d : Exp} {N n : ℕ}

theorem Represents.row (h : Represents d N (f d)) :
    high f (main d) d =
      (main d:K)/6 * head (main d + depth K d N) (numerator K d N) := by
  let k := depth K d N
  have hc := h.cut
  rw [hc.head_high,← mul_one (head _ _),← head_yp k,← hc.head_mul (Cut.yp _)]
  obtain ⟨b,hb⟩ := h
  dsimp [k]
  rw [hb,head_sub,head_sum]
  have hz (i : ℕ) (hi : i ∈ range (depth K d N)) :
      head (main d + depth K d N) (LaurentPolynomial.C (b i) * Y K ^ i) = 0 := by
    rw [head_scale,(Cut.yp i).head_zero (by have := mem_range.mp hi; omega),mul_zero]
  rw [sum_eq_zero hz,sub_zero]
  have ht : Cut (↑(main d + depth K d N)) (numerator K d N) := by
    rw [Nat.cast_add]
    exact Cut.numerator d N
  rw [divided]
  dsimp only
  rw [head_scale,head_sub,ht.head_euler,head_scale,Nat.cast_add,
    show algebraMap ℚ K (1/6) = 1/6 by norm_num]
  ring

theorem Represents.high_log (h : Represents d N (f d)) (hd : main d = n) (hn : n ≠ 0) :
    6 * high f n d / n = head (main d + depth K d N) (numerator K d N) := by
  have h' : (n:K) ≠ 0 := by exact_mod_cast hn
  rw [← hd,h.row]
  rw [← hd] at h'
  field_simp


theorem Stable.high_zero (h : Stable f) : high f 0 0 = 0 := by
  obtain ⟨N,hN⟩ := h.taylor.windows 0
  have he := hN.row
  simpa [main] using he

end Turns.Reversal.Straight.Infinity.Jet
