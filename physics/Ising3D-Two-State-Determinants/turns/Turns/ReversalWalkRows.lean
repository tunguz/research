import Turns.ReversalWalkRowsSmall
import Turns.ReversalWalkRows16
import Turns.ReversalWalkRows18
import Turns.ReversalWalkRows20
import Turns.ReversalWalkRows22
import Turns.ReversalWalkRows24
import Turns.ReversalWalkRows30

/-!
# From the matrix walk to the archive used for the primary tests

All eight components of each exponent vector used for projection
are bounded by the total weight. The separating projections are certified
on the entire possible support, independent of which monomials occur in
the archive or even of the coefficients being tested. In particular a
successful check proves all coefficients, including every omitted zero.

The divided degree-eighteen and ordinary degree-twenty-two rows are
available as `rooted_18` and `rooted_22`, respectively.
-/
namespace Turns.Reversal.Poles.Finite

theorem rooted_archive : ArchiveRows rootedRows :=
  ⟨rooted_8, rooted_10, rooted_12, rooted_14, rooted_16, rooted_20, rooted_24, rooted_30⟩

end Turns.Reversal.Poles.Finite
