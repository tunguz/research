import Turns.ReversalPolesOldMono
import Turns.ReversalPolesOldSupport
import Turns.ReversalPolesOldContract
import Turns.ReversalPolesOldBound
import Turns.ReversalPolesOldReindex

/-!
# Reading the old finite logarithm in the common Laurent expansion

This identity holds for every truncation order. For each supported
monomial choose a radial window containing both the entire coefficient
rectangle and the required central wave degrees. The support bound
allows enlargement to this window before regrouping by active degree.
-/
noncomputable section
namespace Turns.Reversal.Straight.Flux
open Infinity Infinity.Jet Finset
variable {K : Type*} [NormedField K] [CharZero K]

theorem old_read (n N : ℕ) (b : Exp) :
    ∑ m ∈ range 4, ct m b n (old K m N) =
    Substitute.rowCoeff (fun d => PowerSeries.coeff (n + depth K d N)
      (Decay.expand (regular (numerator K d N)))) n b := by
  rw [Substitute.rowCoeff]
  simp only [old_observe]
  rw [sum_comm (s := Substitute.bound n b)]
  refine sum_congr rfl fun m hm => ?_
  rw [old_mono, map_sum, sum_comm (s := Substitute.bound n b)]
  refine sum_congr rfl fun u hu => ?_
  let d : Exp := fun _ => n + b 5 + b 3 + b 4 + (∑ j, u (wi j)/2)
  have hw : n + b 5 + b 3 + b 4 ≤ d 5 := Nat.le_add_right _ _
  have hv : b 5 + (∑ j, u (wi j)/2) ≤ d 5 :=
    Nat.add_le_add_right (by omega) _
  rw [lane_index m n b d u _ hw (lane_bound hm hu n b)]
  exact jetMono_lanes (Good.logarithm m N) (valid_log m N hu) b d n hv

end Turns.Reversal.Straight.Flux
