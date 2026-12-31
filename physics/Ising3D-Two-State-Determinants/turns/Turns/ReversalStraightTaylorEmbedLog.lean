import Turns.ReversalStraightTaylorEmbedRaw
import Turns.ReversalStraightTaylorRaw
import Turns.ReversalStraightFluxLog

/-! # Exact thermal rows from the finite raw logarithm -/

noncomputable section
namespace Turns.Reversal.Straight.Infinity.Jet
open PowerSeries ProjectionMoments ProjectionMoments.Pole

theorem embedJet_rawLog (K : Type*) [Field K] [CharZero K] {y N : ℕ} (hy : y ≤ N) :
    coeff y (embedJet K (rawLog K 3 N)) = coeff y (logOf (graded (embedInput K))) := by
  change coeff y (embedJet K (shortLog N (raw K 3 N))) = _
  rw [shortLog_map,embedJet_raw,Short.coeff_log hy (graded_constant _)]

end Turns.Reversal.Straight.Infinity.Jet
