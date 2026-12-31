import Turns.ReversalRepeatFinTransTail
import Turns.ReversalRepeatFinTransChunks

/-!
# Archive to repeated-case elimination generators

The input is the authenticated ternary row archive and its separate order-22 row.
The comparison expands the substitution on individual monomials and extracts
the required weight. For orders 20 and 22, which have no cube-root reduction,
one shared computation uses the last coordinate Z. Each chart then specializes
this coordinate to -q Z. The packed intermediate results are verified by the
kernel against the source rows before use. In particular, no correctness claim
about the packing script is needed.
-/
namespace Turns.Reversal.Poles.Secondary

/-- The packed elimination input is the secondary initial form of each archived generator. -/
theorem transcription {R : ℕ → Poly} (ha : Finite.ArchiveRows R)
    (h22 : R 22 = Finite.polynomial Finite.F22)
    (q : ℤ) (hq : q = 0 ∨ q = 1 ∨ q = -1) :
    (rows q).map Finite.polynomial = (orders q).map (generator R q) :=
  Trans.combine ha h22 q hq (fun _ h => Trans.merged_eq h) (Trans.agreeTail q hq)

end Turns.Reversal.Poles.Secondary
