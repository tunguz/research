import Turns.ReversalFirstTableSix

/-!
# The remaining fifteen polynomial identities

The order-four and order-six rows are supplied by enumeration. Higher
rows are stated as equalities in five variables over the integers.
The implication to the evaluated identities is uniform in the field.
-/
noncomputable section
namespace Turns.Reversal.Shared
open MvPolynomial

def HigherRows : Prop :=
  ∀ k, 2 ≤ k → k ≤ 16 → cleared (X 0) (X 1) (X 2) (X 3) (X 4) k

theorem HigherRows.polynomial (h : HigherRows) : PolynomialTables := by
  apply PolynomialTables.rest
  intro k hpos hk
  by_cases h1 : k = 1
  · subst k
    exact table_six _ _ _ _ _
  · exact h k (by omega) hk

theorem HigherRows.tables {K : Type*} [NormedField K] (h : HigherRows) : Tables K :=
  h.polynomial.tables

end Turns.Reversal.Shared
