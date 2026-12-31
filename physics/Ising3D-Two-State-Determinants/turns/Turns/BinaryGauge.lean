import Turns.BinaryGaugeRank
import Turns.BinaryGaugePressure
import Turns.Unit

/-!
# Universal upper bound of 73 for the independent-turn Jacobian

Each ray has its own two-dimensional basis. The derivatives of all
coefficients vanish on these changes of basis, including after passing
to the integral unit by lower triangular convolution.
-/

noncomputable section
namespace Turns.Binary.Gauge

open MvPolynomial

variable {K ι : Type*} [Field K]

/-- Rank bound for any finite list of positive degrees at multiplier `1/4`.
The index `d i` gives degree `d i + 1`. No genericity assumption on the
specialization `x` is necessary. -/
theorem pressure_rank_le [CharZero K] [Finite ι] (d : ι → ℕ) (x : Fin 96 → K) :
    (Matrix.of fun i j => eval x (pderiv j (pressure K (d i)))).rank ≤ 73 := by
  classical
  let _ := Fintype.ofFinite ι
  let A := Matrix.of fun i j => ret x (d i) j
  let D := Matrix.diagonal (fun _ : ι => (-1 / 4 : K))
  have he : (Matrix.of fun i j => eval x (pderiv j (pressure K (d i)))) = D * A := by
    ext i j
    rw [Matrix.of_apply, eval_pderiv_pressure]
    exact (Matrix.diagonal_mul (fun _ : ι => (-1 / 4 : K)) A i j).symm
  rw [he]
  exact (Matrix.rank_mul_le_right D A).trans (ret_rank_le d x)

/-- The entire integral coefficient family satisfies the same bound in
every characteristic. -/
theorem unit_rank_le (n : ℕ) (x : Fin 96 → K) :
    (Matrix.of fun i j => aeval x (pderiv j (Unit.F n i))).rank ≤ 73 := by
  let d := fun k : Fin n => 2 * k.val + 3
  let A := Matrix.of fun k j => ret x (d k) j
  let D := Matrix.of fun i k : Fin n =>
    -aeval x (if k ≤ i then Unit.unit (2 * (i.val - k.val)) else 0)
  have he : (Matrix.of fun i j => aeval x (pderiv j (Unit.F n i))) = D * A := by
    ext i j
    rw [Matrix.of_apply, Unit.pderiv_F, map_sum, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [D, A, Matrix.of_apply, map_mul, neg_mul, ret, Walk.walks_eq]
    rw [Unit.logPartial, map_neg, Walk.walks_eq, Walk.map_walks, Unit.aeval_T, mul_neg]
  rw [he]
  exact (Matrix.rank_mul_le_right D A).trans (ret_rank_le d x)

end Turns.Binary.Gauge
