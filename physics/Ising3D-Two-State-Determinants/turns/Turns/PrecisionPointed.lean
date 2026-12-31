import Turns.PrecisionFacetDef
import Turns.PrecisionWords
import Turns.CycleTraceLowBridge

/-!
# Splitting the rooted word into three axis factors

All transition weights are constant in the bond and phase variables. They
therefore factor out of the coefficient and the spatial constant term
without a change of order in any infinite sum.
-/

namespace Turns.Precision
open Leading Leading.TraceWord CyclicAlgebra CycleSeries PowerSeries

private theorem coeff_lift_right {F : Type*} [CommRing F] (u : S F) (a : F) (n : ℕ) :
    (coeff n (u * lift F a)).coeff 0 = (coeff n u).coeff 0 * a := by
  change (coeff n (u * C (AddMonoidAlgebra.single (0 : Walk.Site) a))).coeff 0 = _
  rw [coeff_mul_C, AddMonoidAlgebra.coeff_mul_single_apply, neg_zero, zero_add]

theorem pointed_facet {F : Type*} [CommRing F] {r : ℕ} (D : Full F) (δ h : F)
    (n : ℕ) (w : Rooted r) :
    (coeff (2*n) (CycleTraceRoot.pointed (g δ h) (fun l => X * d⁄dX (g δ h l))
      ((lift F).mapMatrix D) w.val)).coeff 0 =
      (coeff (2*n) (∏ j, facet δ h w.val j)).coeff 0 * ∏ i, D (w.val i) (w.val (i+1)) := by
  rw [CycleTraceRoot.pointed_eq, ← coeff_lift_right, map_prod]
  rfl

theorem product_eq {F : Type*} [NormedField F] {r : ℕ}
    (x : Parameters F) (w : Rooted r) (d : Fin 3 → ℕ) :
    (index ⟨r,w,d⟩).traceProduct x = x.δ ^ (∑ j, d j) *
      ∏ i, x.block (w.val i) (w.val (i+1)) := by
  rw [← Low.block_product x w.val, TraceIndex.traceProduct, TraceIndex.traceProduct]
  rw [show (mkIndex w.val 0).degree = 0 by rfl, pow_zero, one_mul]
  rfl

end Turns.Precision
