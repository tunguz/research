import Turns.ReversalPolesBridgeMark
import Turns.ReversalPolesBridgeMarkGeneric
import Turns.ReversalPolesFluxClose

/-! # The second chart evaluates to one third of its finite logarithm -/
noncomputable section
namespace Turns.Reversal.Straight.Flux

theorem three_marked (K : Type*) [Field K] [CharZero K] (m N t : ℕ) :
    3 * marked K m N t =
      logN (N-1) (markEval K m ((Mark.Projection.datum K m t).determinant N)) :=
  marked_sum (markEval K m) N ((Mark.Projection.datum K m t).determinant N)

theorem logN_pred_close {A : Type*} [CommRing A] [Algebra ℚ A] (N : ℕ)
    {F : Graded A} (h : Close 1 F 1) :
    Close (N:ℤ) (logN (N-1) F) (logN N F) := by
  cases N with
  | zero => exact Close.refl _ _
  | succ n =>
    apply Close.symm
    rw [Close,logN,logN,Nat.add_sub_cancel,Finset.sum_range_succ,add_sub_cancel_left]
    have hf : At 1 (1-F) := h.symm
    exact (At.left_scalar _).mul_le (hf.pow _) (by simp)

theorem three_marked_close (K : Type*) [Field K] [CharZero K] (m N t : ℕ)
    (h : Close 1 (markEval K m ((Mark.Projection.datum K m t).determinant N)) 1) :
    Close (N:ℤ) (3 * marked K m N t)
      (logN N (markEval K m ((Mark.Projection.datum K m t).determinant N))) := by
  rw [three_marked]
  exact logN_pred_close N h

end Turns.Reversal.Straight.Flux
