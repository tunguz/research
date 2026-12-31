import Turns.ReversalSharedInteger
import Turns.ReversalFirstSmall
import Turns.ReversalFirstSmallLift
import Turns.ReversalSharedFourteen
import Turns.ReversalFirstEighteen

/-!
# Kernel checks for the shared-eigenvalue case

Degrees four and six use direct enumeration. Degrees eight through
eighteen use signed-integer samples, each checked in the kernel.
These eight identities suffice for both shared charts. The stronger
predicate Remaining for the original table through degree 36 is retained
for compatibility and is unused by shortTables.
-/
noncomputable section
namespace Turns.Reversal.Shared.Packing
open Short

theorem short_entries {k : ℕ} (h2 : 2 ≤ k) (h5 : k ≤ 5) : Entry k := by
  apply Entry.of_row (by omega)
  interval_cases k
  · exact row_eq (by decide) shape8 check8
  · exact row_eq (by decide) shape10 check10
  · exact row_eq (by decide) shape12 check12
  · exact row_eq (by decide) shape_fourteen check_fourteen

def Remaining : Prop := ∀ k, 6 ≤ k → k ≤ 16 → Entry k

theorem Remaining.checks (h : Remaining) : Checks := by
  intro k h2 h16
  rcases le_or_gt k 5 with h5|h6
  · exact short_entries h2 h5
  · exact h k h6 h16

theorem Remaining.higher (h : Remaining) : HigherRows := h.checks.higher

theorem remaining_iff : Remaining ↔ HigherRows :=
  ⟨Remaining.higher, fun h k h6 h16 => checks_iff.mpr h k (by omega) h16⟩

theorem Remaining.tables {K : Type*} [NormedField K] (h : Remaining) : Tables K :=
  h.checks.tables

end Turns.Reversal.Shared.Packing

namespace Turns.Reversal.Shared
open Packing MvPolynomial

/-- The entire table needed in the two charts, over the integers. -/
theorem shortCleared {k : ℕ} (hk : k ≤ 7) :
    cleared (X 0) (X 1) (X 2) (X 3) (X 4) k := by
  interval_cases k
  · exact table_four _ _ _ _ _
  · exact table_six _ _ _ _ _
  · exact row_hom (by decide) (Short.row_eq (by decide) Short.shape8 Short.check8)
  · exact row_hom (by decide) (Short.row_eq (by decide) Short.shape10 Short.check10)
  · exact row_hom (by decide) (Short.row_eq (by decide) Short.shape12 Short.check12)
  · exact row_hom (by decide) (Short.row_eq (by decide) Short.shape_fourteen Short.check_fourteen)
  · exact row_hom (by decide) (Tight.row_eq (by decide) Tight.shape16 Tight.check16)
  · exact row_hom (by decide) (Tight.row_eq (by decide) Tight.shape18 Tight.check18)

/-- The exact shared-chart identities via evaluation and cancellation of θ. -/
theorem shortTables {K : Type*} [NormedField K] : Tables K :=
  fun θ D E r i hθ _k hk => table_of_cleared (shortCleared hk) θ D E r i hθ

end Turns.Reversal.Shared
