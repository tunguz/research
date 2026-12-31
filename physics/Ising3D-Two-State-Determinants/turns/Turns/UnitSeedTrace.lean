import Turns.BinaryStep
import Turns.SeedMoment
import Turns.UnitBlocks

/-! # The integral representative of the triangular binary seed

The packed four-bit blocks give the same integer entries as the two scalar
channels and the upper-right mask. Thus their entire moment sequences agree.
-/

namespace Turns.Unit

/-- Lift each bit to the integer zero or one before computing any moments. -/
def seedInt (j : Fin 96) : ℤ :=
  if (Binary.Packed.block74 (j.val / 4)).testBit (j.val % 4) then 1 else 0

theorem blocks_seedInt : blocks seedInt = Seed.seedBlocks := by
  funext ⟨i, s⟩ ⟨j, t⟩
  ext a b
  fin_cases i <;> cases s <;> fin_cases j <;> cases t <;> fin_cases a <;> fin_cases b <;> decide

theorem moment_seedInt (n : ℕ) :
    Walk.moment (blocks seedInt) n = (Seed.trace Seed.sBits n : ℤ) + Seed.trace Seed.qBits n := by
  rw [blocks_seedInt, Seed.seed_moment]

end Turns.Unit
