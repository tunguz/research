import Turns.PrecisionFacetDef
import Turns.CycleTraceRootSlow
import Turns.CycleTransformMap

/-!
# Transport of the axis factors

The exchange of slow and bond degree is coefficientwise. It commutes
with the derivative of either marked ray, including at degree zero.
-/

namespace Turns.Precision

open PowerSeries Leading.TraceWord CycleSeries
open CycleTraceRoot (power swap h swap_fast swap_slow swap_fast_marked swap_slow_marked)

variable {R R' : Type*} [CommRing R] [CommRing R'] {n : ℕ}

private theorem map_power (f : R →+* R') (u v : R) (m : ℕ) (b : Bool) :
    f (power u v m b) = power (f u) (f v) m b := by
  cases b <;> simp [power]

theorem map_facet (f : R →+* R') (δ h : R) (w : Word n) (j : Fin 3) :
    PowerSeries.map (AddMonoidAlgebra.mapRingHom Walk.Site f) (facet δ h w j) =
      facet (f δ) (f h) w j := by
  simp only [facet, map_mul, map_power, map_X, map_g, map_diff_g]

theorem swap_facet (w : Word n) (j : Fin 3) (d : ℕ) :
    coeff d (swap (facet X h w j)) = Phase.evaluate ℤ j (a w j) (fastRoot w j)
      (slowPart (slowRoot w j) (b w j) d) := by
  rw [facet, map_mul, map_power, map_power, swap_fast, swap_slow,
    swap_fast_marked, swap_slow_marked, ← map_power, ← map_power, coeff_C_mul, coeff_map]
  rfl

end Turns.Precision
