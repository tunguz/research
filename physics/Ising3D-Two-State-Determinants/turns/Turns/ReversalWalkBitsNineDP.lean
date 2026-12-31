import Turns.ReversalWalkBitsNineStep
import Turns.ReversalWalkPackDPSymmetry

/-!
# Packed evaluation of every common-turn trace modulo nine

The visible operations are just shifts and Boolean operations. The correctness
proof identifies each channel with the group-algebra transfer, including the
initial and terminal closures. The symmetry reduction has a guard for orders
above the box bound. No geometric or injectivity condition on the exponents
is needed for this evaluation identity.
-/
namespace Turns.Reversal.Packed.Nine
open ReversalMixed.Walks
open Transverse (canonical canonical_eq)

variable (m : ℕ) (w : Fin 8 → ℕ)

namespace Step

def suffix : ℕ → ℕ → ℕ → Vec Pair
  | 0, d, u =>
    if d == newOrigin then move m w u start blank blank blank blank blank else blank
  | n+1, d, u =>
    let s := canonical (n+1) d u
    match s.1+1, s.2+1 with
    | d+1, i+1 =>
      if newDist (d%64) + newDist (d/64%64) + newDist (d/4096) > n+1 then blank else
      move m w i (suffix n (d+1) 0) (suffix n (d-1) 1)
        (suffix n (d+64) 2) (suffix n (d-64) 3)
        (suffix n (d+4096) 4) (suffix n (d-4096) 5)
    | _, _ => blank

theorem read_suffix [NeZero m] (n d u : ℕ) :
    read m (suffix m w n d u) = newSuffix (inputsX (point m w)) n d u := by
  induction n generalizing d u with
  | zero =>
    rw [suffix,newSuffix]
    split
    · rw [read_move,read_start,read_blank]
    · exact read_blank m
  | succ n ih =>
    rw [suffix, ← canonical_eq _ (n+1) d u, newSuffix]
    dsimp only
    split
    · exact read_blank m
    · rw [read_move,ih,ih,ih,ih,ih,ih]

end Step

/-- The argument n is the half-length of the closed walk. -/
def packed (n : ℕ) : Pair :=
  Step.finish m w (Step.suffix m w (2*n-1) (newOrigin+1) 0)

theorem decode_packed [NeZero m] (n : ℕ) :
    decode m (packed m w n) = close (inputsX (point m w)) (newRoot (inputsX (point m w)) n) := by
  rw [packed, Step.read_finish, Step.read_suffix, newRoot]

end Turns.Reversal.Packed.Nine
