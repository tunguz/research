import Turns.ReversalDecayBackwardLog
import Turns.ReversalDecayMomentPoly
import Turns.ReversalDecayJet
import Turns.ReversalDecayTail
import Turns.ReversalDecayIntegral

/-!
# Prime-three decay and projection for the uniform reversal family

* `Decay.PoleGroup.laurent_zero` is the grouped uniform precision theorem
  with arbitrary Laurent shifts and order-dependent pole multiplicities.
* `Decay.PoleGroup.factor_zero_of_traces` handles the proper multiplicative
  factor at infinity, with all parameter logarithm denominators cleared by
  a single scalar.
* `Projection.SectorSeries.ofTraces` and `Projection.SectorSeries.initial`
  pass from unprojected trace rows to the three leading equations when
  the four active sectors and their leading forms are given.
* `Reversal.ProjectionMoments.Pole.Explicit.nonnegative_integral`
  gives subring integrality for each sector Euler derivative to all orders,
  including after the two thermal shifts.
* `Decay.Backward.zero_of_log` is the two-unit backward transfer for
  a normalized determinant perturbation.
-/
