import Turns.ReversalProjectionFluxMarkedCalc
import Turns.ReversalProjectionFluxOldCalc
import Turns.ReversalPolesBridgeMarked
import Turns.ReversalPolesBridgeLog

/-!
# Equality to every prescribed order at the second straight scale

Both truncations live in the same graded ring. The geometric inverses,
the determinant corrections and the logarithmic truncation all retain
precision N. In particular the active variables need not be evaluated
analytically, and the coefficient statement has no ramification cutoff.
-/
noncomputable section
namespace Turns.Reversal.Straight.Flux
variable (K : Type*) [Field K] [CharZero K]
theorem old_close_marked (m N t : ℕ) (hN : 0 < N) (ht : N ≤ t) :
    Close (N:ℤ) (old K m N)
      (3 * marked K m N t +
        (logN N (oldDen K m N 0) + logN N (oldDen K m N 1) + logN N (oldDen K m N 2))) := by
  have hd (j : Fin 3) : Close 1 (oldDen K m N j) 1 := Old.norm K m N j hN
  obtain ⟨he,hg⟩ := Ratio.log_product N hN (Ratio.old_close K m N) (Old.det K m N)
    (Ratio.all_units K m N t ht) (hd 0) (hd 1) (hd 2) (Ratio.mark_ratio K m N t)
  rw [old_eq]
  exact he.trans ((three_marked_close K m N t hg).symm.add (Close.refl _ _))
end Turns.Reversal.Straight.Flux
