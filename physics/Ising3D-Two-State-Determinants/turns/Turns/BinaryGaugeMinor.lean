import Turns.BinaryGaugeBase
import Turns.LiftBinary

/-! # A nonsingular minor of the infinitesimal gauge action

The rows left out of the 73-column Jacobian minor at `block148` index
a square minor of the tangent matrix. Both its entries and the proposed
inverse are checked in the kernel.
-/

namespace Turns.Binary.Gauge

private def selected : Vector (Fin 96) 23 := #v[
  59, 64, 65, 68, 69, 72, 73, 74,
  77, 79, 80, 82, 83, 84, 86, 87,
  88, 89, 90, 92, 93, 94, 95]

private def rows : Vector Nat 23 := #v[
  0x024000, 0x010005, 0x01000a, 0x030050, 0x0100a0, 0x030500, 0x010a00, 0x0c0100,
  0x018000, 0x040000, 0x300001, 0x400001, 0x000002, 0x200000, 0x000010, 0x000020,
  0x100100, 0x000200, 0x400000, 0x305000, 0x10a000, 0x401000, 0x402000]

private def inv : Vector Nat 23 := #v[
  0x040800, 0x001000, 0x542502, 0x503d04, 0x004000, 0x008000, 0x786109, 0x50ad10,
  0x052c00, 0x020000, 0x7d0d21, 0x522d40, 0x240000, 0x440000, 0x280c00, 0x502c00,
  0x502d00, 0x280c01, 0x000200, 0x052e80, 0x042c00, 0x002000, 0x040000]

private def select (i : Fin 23) : Fin 96 := selected[i]

private theorem entries (i j : Fin 23) :
    tangent (Lift.seed Packed.block148) (select i) j = bit rows[i] j.val := by
  revert i j
  decide +kernel

theorem exists_tangent_minor :
    ∃ e : Fin 23 → Fin 96, ((tangent (Lift.seed Packed.block148)).submatrix e id).det ≠ 0 := by
  refine ⟨select, ?_⟩
  have he : (tangent (Lift.seed Packed.block148)).submatrix select id = matrix 23 rows :=
    Matrix.ext fun i j => entries i j
  rw [he]
  have hinv : matrix 23 inv * matrix 23 rows = 1 :=
    check rows inv (id : Fin 23 → Fin 23) (by decide +kernel)
  exact det_ne_zero hinv

/-- The action has 23 independent tangent directions at the binary point. -/
theorem tangent_rank : (tangent (Lift.seed Packed.block148)).rank = 23 := by
  obtain ⟨e, he⟩ := exists_tangent_minor
  apply le_antisymm
  · simpa using Matrix.rank_le_card_width (tangent (Lift.seed Packed.block148))
  · simpa [Matrix.rank_of_det_ne_zero he] using
      Matrix.rank_submatrix_le (tangent (Lift.seed Packed.block148)) e id

end Turns.Binary.Gauge
