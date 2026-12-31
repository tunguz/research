import Turns.PrecisionEvaluate
import Turns.PrecisionPointed
import Turns.PrecisionAxisKernel
import Turns.PrecisionFacet
import Turns.CycleTraceRootSeries

/-!
# The Taylor identity for a single rooted word

First interchange the slow and bond variables as a formal identity over ℤ.
Then specialize the slow variable in the complete ultrametric field. This
step is independent of the block entries. All three slow degrees are summed
unconditionally.
-/

noncomputable section
namespace Turns.Precision

open PowerSeries Leading Leading.TraceWord CyclicAlgebra CycleSeries
open CycleTraceRoot (swap coeff_swap CT)

variable {F : Type*} [NormedField F] [IsUltrametricDist F] [CompleteSpace F] {δ : F}

theorem eval_swap_prod (hd : ‖δ‖ < 1) (A : Fin 3 → S (ℤ⟦X⟧)) (n : ℕ) :
    HasSum (fun d : Fin 3 → ℕ =>
      (CT ℤ n (∏ j, coeff (d j) (swap (A j))) : F) * δ ^ (∑ j, d j))
      ((coeff n (∏ j, PowerSeries.map (AddMonoidAlgebra.mapRingHom Walk.Site (evalSmall hd))
        (A j))).coeff 0) := by
  have he : ∀ k, coeff k ((coeff n (∏ j, A j)).coeff 0) =
      CT ℤ n (coeff k (∏ j, swap (A j))) := by
    intro k
    rw [← map_prod]
    exact (coeff_swap _ _ _ _).symm
  rw [← map_prod, coeff_map, AddMonoidAlgebra.coeff_mapRingHom]
  exact eval_prod hd (CT ℤ n) (fun j => swap (A j)) _ he

variable {r : ℕ}

/-- The fixed-word coefficient before transition factors are restored. -/
theorem eval_word (hd : ‖δ‖ < 1) (n : ℕ) (w : Rooted r) :
    HasSum (fun d : Fin 3 → ℕ => ((coeff n (Decay.expand (kernel ⟨r,w,d⟩)) : ℤ) : F) *
      δ ^ (∑ j, d j))
      ((coeff (2*n) (∏ j, facet δ (2/(1-δ)) w.val j)).coeff 0) := by
  have he := eval_swap_prod hd (facet X CycleTraceRoot.h w.val) (2*n)
  have hh : evalSmall hd CycleTraceRoot.h = 2 / (1-δ) := evalSmall_two hd
  simp only [map_facet, swap_facet, hh, evalSmall_X] at he
  refine he.congr_fun fun d => ?_
  rw [← ct_eval_kernel, CycleBoth.coeff_ct]
  rfl

/-- A general transition matrix is allowed in this identity. -/
theorem wordCoeff_eq_full (D : Full F) (hd : ‖δ‖ < 1) (n r : ℕ) (w : Rooted r) :
    (∑' d : Fin 3 → ℕ, ((coeff n (Decay.expand (kernel ⟨r,w,d⟩)) : ℤ) : F) *
      (δ ^ (∑ j, d j) * ∏ i, D (w.val i) (w.val (i+1)))) =
    (coeff (2*n) (CycleTraceRoot.pointed (g δ (2/(1-δ)))
      (fun l => X * d⁄dX (g δ (2/(1-δ)) l)) ((lift F).mapMatrix D) w.val)).coeff 0 := by
  rw [pointed_facet]
  simpa only [mul_assoc] using
    ((eval_word hd n w).mul_right (∏ i, D (w.val i) (w.val (i+1)))).tsum_eq

theorem wordCoeff_eq {x : Parameters F} (hd : ‖x.δ‖ < 1) (n r : ℕ) (w : Rooted r) :
    wordCoeff x n r w =
    (coeff (2*n) (CycleTraceRoot.pointed (g x.δ (2/(1-x.δ)))
      (fun l => X * d⁄dX (g x.δ (2/(1-x.δ)) l)) ((lift F).mapMatrix x.block) w.val)).coeff 0 := by
  simp only [wordCoeff, product_eq]
  exact wordCoeff_eq_full x.block hd n r w

end Turns.Precision
