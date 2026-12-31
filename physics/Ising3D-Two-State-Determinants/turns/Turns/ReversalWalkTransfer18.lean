import Turns.ReversalWalkTransferDivide
import Turns.ReversalWalkBitsNineDP

/-! # The projected divided row through a single order-eighteen transfer -/
namespace Turns.Reversal.Packed

def packed18 (m : ℕ) (w : Weights) : Pair :=
  Nine.dividedBits m w (Nine.packed m w 9)

theorem project_dividedRow (m : ℕ) [NeZero m] (w : Weights) :
    project m w (MvPolynomial.map (Int.castRingHom (ZMod 3)) Poles.dividedRow) =
      decode m (packed18 m w) := by
  apply Nine.project_divided
  exact (Nine.decode_packed m w 9).trans
    (Nine.project_reduced m w (n := 9) (by decide) (by decide)).symm

end Turns.Reversal.Packed
