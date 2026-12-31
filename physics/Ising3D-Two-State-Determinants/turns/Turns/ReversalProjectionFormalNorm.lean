import Turns.ReversalProjectionFormalSeries

/-! # Constructing the formal norm from the regularized logarithm

Only finitely many powers enter each equation. This includes every pair in
the convolution, because both components are bounded by their sum.
-/
noncomputable section
namespace Turns.Reversal.Straight.Infinity
open Finset PowerSeries
open scoped LaurentPolynomial PowerSeries

variable {K : Type*} [NormedField K] [CharZero K] {F : Exp → K[T;T⁻¹]}

namespace Formal

theorem norm_conv (h0 : F 0 = 0) {L : Exp → K[T;T⁻¹]} (hz : L 0 = 0)
    (hl : ∀ d, X * derivative (Decay.expand (L d)) = 6 * Decay.expand (F d)) :
    Conv 1 (series L) F := by
  refine ⟨one_ne_zero,h0,fun d => ?_⟩
  let m := (index d).degree + 1
  rw [map_one,one_mul,truncate L hz d (m+1) (by dsimp [m];omega), map_sum,map_sum,mul_sum,
    sum_range_succ',derivative_zero,add_zero]
  simp_rw [derivative_term L F hl]
  rw [← mul_sum,sum_comm]
  congr 1
  refine sum_congr rfl fun ab hab => ?_
  rw [truncate L hz ab.1 m (Nat.lt_succ_of_le (degree_le hab)),map_sum,sum_mul]

end Formal

theorem exists_formal_norm (h0 : F 0 = 0)
    (hl : ∀ d, ∃ L : K[T;T⁻¹], X * derivative (Decay.expand L) = 6 * Decay.expand (F d) ∧
      constantCoeff (Decay.expand L) = 0) :
    ∃ Z : Exp → K[T;T⁻¹], Z 0 = 1 ∧
      (∀ d, d ≠ 0 → constantCoeff (Decay.expand (Z d)) = 0) ∧ Conv 1 Z F := by
  choose f hf he using hl
  let L (d : Exp) := if d = 0 then (0 : K[T;T⁻¹]) else f d
  refine ⟨Formal.series L,Formal.series_one L,?_,Formal.norm_conv h0 (by simp [L]) ?_⟩
  · have hu (d : Exp) : constantCoeff (Decay.expand (L d)) = 0 := by
      unfold L; split <;> simp [he]
    exact fun d hd => Formal.series_zero L hu hd
  · intro d
    unfold L
    split
    · rename_i h
      simp [h,h0]
    · exact hf _

end Turns.Reversal.Straight.Infinity
