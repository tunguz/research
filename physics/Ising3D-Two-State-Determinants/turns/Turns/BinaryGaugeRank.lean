import Turns.BinaryGaugeMinor
import Turns.BinaryGaugeTrace
import Turns.SpinRank

/-!
# The all-orders rank bound for independent turns

The 23 tangent columns are independent over the integral polynomial ring
because a fixed minor survives reduction at a binary point. Every return row
annihilates these columns. Specialization cannot raise rank, so this gives
a bound even at points where the infinitesimal action loses rank.
-/

noncomputable section
namespace Turns.Binary.Gauge

open MvPolynomial

variable {ι K : Type*} [Finite ι] [Field K]

/-- The universal 96 turn coordinates over the integers. -/
def coordinates : Fin 96 → Unit.Poly := X

private theorem aeval_tangent (x : Fin 96 → K) :
    (tangent coordinates).map (aeval x) = tangent x := by
  ext j k
  have hb (u : Walk.Ray) :
      (basis k u : Walk.Mat Unit.Poly).map (aeval x) = basis k u := by
    ext r s
    simp [basis, apply_ite (aeval x)]
  have he (u v : Walk.Ray) :
      (Unit.blocks coordinates u v).map (aeval x) = Unit.blocks x u v :=
    congrFun (congrFun (Unit.aeval_T x) u) v
  simp only [tangent, Matrix.map_apply, Matrix.of_apply]
  change (Matrix.map _ (aeval x)) _ _ = _
  rw [Matrix.map_sub _ (map_sub _), Matrix.map_mul, Matrix.map_mul, hb, hb, he]

/-- Rank after evaluation in any field is bounded by polynomial rank. -/
private theorem specialize_rank {m : ℕ} (A : Matrix ι (Fin m) Unit.Poly) (x : Fin 96 → K) :
    (A.map (aeval x)).rank ≤ A.rank := by
  obtain ⟨r, c, h⟩ := SpinRank.exists_full_rank_minor (A.map (aeval x))
  have hn : (A.submatrix r c).det ≠ 0 := by
    intro hz
    let φ : Unit.Poly →+* K := (aeval x).toRingHom
    change ((A.map φ).submatrix r c).det ≠ 0 at h
    rw [Matrix.submatrix_map, ← RingHom.mapMatrix_apply, ← RingHom.map_det, hz, map_zero] at h
    exact h rfl
  simpa [Matrix.rank_of_det_ne_zero hn] using Matrix.rank_submatrix_le A r c

theorem tangent_rank_poly : (tangent coordinates).rank = 23 := by
  have h := specialize_rank (tangent coordinates) (Lift.seed Packed.block148)
  rw [aeval_tangent, tangent_rank] at h
  exact le_antisymm (by simpa using Matrix.rank_le_card_width (tangent coordinates)) h

/-- No finite choice of degrees increases the logarithmic Jacobian rank beyond
73, even after specializing to arbitrary values of the 96 entries. The index
`d i` specifies a marked walk of length `d i + 1`. -/
theorem ret_rank_le (d : ι → ℕ) (x : Fin 96 → K) :
    (Matrix.of fun i j => ret x (d i) j).rank ≤ 73 := by
  let A := Matrix.of fun i j => ret coordinates (d i) j
  have hzero : A * tangent coordinates = 0 := by
    apply Matrix.ext
    intro i k
    exact ret_tangent coordinates (d i) k
  have hr := Matrix.rank_mul_ge A (tangent coordinates)
  rw [hzero, Matrix.rank_zero, tangent_rank_poly, Fintype.card_fin] at hr
  have he : A.map (aeval x) = Matrix.of fun i j => ret x (d i) j := by
    ext i j
    simp only [A, Matrix.map_apply, Matrix.of_apply, ret, Walk.walks_eq, Walk.map_walks]
    change Walk.walks (Walk.mapBlocks (aeval x) Unit.T) _ _ _ _ = _
    rw [Unit.aeval_T]
  rw [← he]
  exact (specialize_rank A x).trans (by omega)

end Turns.Binary.Gauge
