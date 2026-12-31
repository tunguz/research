import Turns.ReversalFiniteAllRows
import Turns.ReversalFinitePrimary

/-! # All seven primary memberships from the unaltered archived rows

The order-six substitution, both auxiliary signs, the divided row, and
the pressure values are included. Orders 26 and 28 are unnecessary.
-/
namespace Turns.Reversal.Conv
open Poles.Finite

theorem archive_primary {R : ℕ → Poly} (ha : ArchiveRows R)
    (h18 : R 18 = polynomial F18) (h22 : R 22 = polynomial F22) :
    Poles.Primary R :=
  (archive_transcription ha h18 h22).primary

end Turns.Reversal.Conv
