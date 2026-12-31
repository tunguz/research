import Turns.ReversalProjectionFluxOld
import Turns.ReversalProjectionFluxApprox

/-! # The active geometric truncation does not lower the precision -/
noncomputable section
namespace Turns.Reversal.Straight.Flux.Ratio
open Infinity.Jet

variable (K : Type*) [Field K] (m N : ℕ)

theorem old_diag (j : Fin 3) :
    Approx N (Adjust.diag (Old.s K) (Old.i K m N j)) (Tensor.H (Old.s K) (Old.i K m N j)) :=
  Approx.make (by omega) (Old.diag K m N j).at_zero (adj_diag (Old.active_inv K m N j))

theorem old_mix (j : Fin 3) :
    Approx N (Tensor.U (Old.s K) (Old.i K m N j)) (Tensor.U (Old.s K) (Old.i K m N j)) :=
  Approx.refl ((Old.U K m N j).mono (by decide))

theorem old_pair (j k : Fin 3) :
    Approx N (Adjust.pair (Old.s K) (Old.i K m N j) (Old.i K m N k))
      (Tensor.cross (Old.s K) (Old.i K m N j) (Old.i K m N k)) :=
  Approx.make (by omega) ((Old.pair K m N j k).mono (by decide))
    (adj_pair (Old.active_inv K m N j) (Old.active_inv K m N k)
      (Old.active_z K m N j) (Old.active_z K m N k)
      (Old.mixed_multiplier K m N j k) (Old.mixed_multiplier K m N k j))

theorem old_close :
    Close N (Adjust.det (Old.s K) (Old.i K m N 0) (Old.i K m N 1) (Old.i K m N 2))
      (Tensor.value (Old.s K) (Old.i K m N 0) (Old.i K m N 1) (Old.i K m N 2)) :=
  (Approx.tri (old_diag K m N 0) (old_diag K m N 1) (old_diag K m N 2)
    (old_mix K m N 0) (old_mix K m N 1) (old_mix K m N 2)
    (old_pair K m N 0 1) (old_pair K m N 1 2) (old_pair K m N 2 0)).close

end Turns.Reversal.Straight.Flux.Ratio
