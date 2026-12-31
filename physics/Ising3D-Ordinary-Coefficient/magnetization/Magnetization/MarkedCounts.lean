import Magnetization.MarkedFinite

/-!
# Counting the two graph tables

This is an executable version of the finite prescription. A table entry at
activity degree `j` enumerates only the `j`-element subsets. Even this version
is intended for very small orders.
-/

open IsingGalois

namespace Magnetization

section Graph

variable {V : Type} [Fintype V] [DecidableEq V] (g : SimpleGraph V) [DecidableRel g.Adj]

/-- Inspect only unordered pairs of occupied vertices. -/
def occupiedEdges (S : Finset V) : ℕ :=
  (S.sym2.filter fun e ↦ e ∈ g.edgeSet).card

theorem occupiedEdges_eq (S : Finset V) : occupiedEdges g S = edgesIn g S := by
  rw [occupiedEdges, edgesIn, g.filter_edgeFinset_toFinset_subset]
  congr 1
  ext e
  simp [and_comm]

/-- Unmarked graph counts at a given pair of exponents. -/
def activityTable (j k : ℕ) : ℤ :=
  (((Finset.univ.powersetCard j).filter fun S : Finset V ↦
    3*j - occupiedEdges g S = k).card : ℤ)

/-- Counts with the additional requirement that `o` be occupied. -/
def markedActivityTable (o : V) (j k : ℕ) : ℤ :=
  (((Finset.univ.powersetCard j).filter fun S : Finset V ↦
    o ∈ S ∧ 3*j - occupiedEdges g S = k).card : ℤ)

theorem activityTable_eq : activityTable g = graphTable (Qpoly g) := by
  funext j k
  rw [activityTable, Qpoly_table]
  congr 2
  ext S
  simp [Finset.mem_powersetCard, occupiedEdges_eq]
  grind

theorem markedActivityTable_eq (o : V) :
    markedActivityTable g o = graphTable (markedQ g o) := by
  funext j k
  rw [markedActivityTable, markedQ_table]
  congr 2
  ext S
  simp [Finset.mem_powersetCard, occupiedEdges_eq]
  grind

end Graph

/-- Integer output of the finite algorithm on the side `2n+1` periodic cube. -/
def torusCoefficient (n k : ℕ) : ℤ :=
  finiteCoefficient (activityTable (torusGraph (2*n+1)))
    (markedActivityTable (torusGraph (2*n+1)) 0) n k

end Magnetization
