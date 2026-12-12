import OrderCatalog
import OrderParity

/- Axis exchange preserves the defect sign exactly in odd orders.
At every even order each lens label gives a separate connected branch. -/
open Set Metric Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 500000
noncomputable section
namespace PC3461.Catalog
open Negative
attribute [local fun_prop] analyticAt_fst analyticAt_snd AnalyticAt.prod


variable {X Y : Point} {n : ℕ} [NeZero n]

theorem parity (h : X ∈ otherSet) : (X.above ↔ X.flip.above) ↔ Odd X.order := by
  rw [Point.above,Point.above,coordinates]
  exact Nodal.parity (u:=shooting X) h

theorem component_odd (h : X ∈ otherSet) (e : X.flip ∈ connectedComponentIn otherSet X) :
    Odd X.order := (parity h).mp (side_component h e).symm

theorem symmetric_odd (h : X ∈ otherSet) (e : X=X.flip) : Odd X.order :=
  component_odd h (by rw [← e]; exact mem_connectedComponentIn h)

theorem even_separate (h : X ∈ otherSet) (e : Even X.order) :
    X.flip ∉ connectedComponentIn otherSet X :=
  fun l => (Nat.not_even_iff_odd.mpr (component_odd h l)) e

theorem even_labels (h : X ∈ otherSet) (e : Even X.order) :
    (above otherSet X n).ncard=n.totient := paired other_set h (even_separate h e)

theorem odd_side_local (h : X ∈ otherSet) (e : Odd X.order)
    (m : localClass Y ∈ connectedComponentIn (localPart otherSet) (localClass X)) :
    Y.above ↔ X.above := by
  have d : Odd Y.order := (order_local h m).symm ▸ e
  rcases (local_component other_set h Y).mp m with l|l
  · exact side_component h l
  have w := (other_set _).mp (connectedComponentIn_subset otherSet X l)
  exact ((parity w).mpr d).trans (side_component h l)

theorem odd_side_total (h : X ∈ otherSet) (e : Odd X.order) {q w : Label}
    (m : totalClass (Y,w) ∈ connectedComponentIn (totalPart otherSet) (totalClass (X,q))) :
    Y.above ↔ X.above := by
  apply odd_side_local h e
  exact (local_component other_set h Y).mpr
    (((total_component other_set h Y q w).mp m).imp And.left And.left)

#print axioms parity
#print axioms component_odd
#print axioms symmetric_odd
#print axioms even_labels
#print axioms odd_side_local
#print axioms odd_side_total
end PC3461.Catalog
end
