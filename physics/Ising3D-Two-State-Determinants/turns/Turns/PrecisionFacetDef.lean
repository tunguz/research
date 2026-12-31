import Turns.CycleTraceRootWord
import Turns.CycleTransformDefs

noncomputable section
namespace Turns.Precision

open PowerSeries Leading.TraceWord CycleSeries

/-- At each axis the active and slow powers have independent multiplicities.
Only one of the six powers carries the Euler derivative. -/
def facet {R : Type*} [CommRing R] {n : ℕ} (δ h : R) (w : Word n) (j : Fin 3) : S R :=
  CycleTraceRoot.power (g δ h (.inl j)) (X * d⁄dX (g δ h (.inl j))) (a w j) (fastRoot w j) *
  CycleTraceRoot.power (g δ h (.inr j)) (X * d⁄dX (g δ h (.inr j))) (b w j) (slowRoot w j)

end Turns.Precision
