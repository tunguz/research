import OrderResult
import CatalogBranchCounts

/- Every connected non-Kerr component has a single nodal order.
This descends to local and global branches after all identifications. -/
open Set Metric Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 500000
noncomputable section
namespace PC3461.Catalog
open Negative
attribute [local fun_prop] analyticAt_fst analyticAt_snd AnalyticAt.prod

def Point.order (X : Point) := Nodal.order (shooting X)
def Point.above (X : Point) : Prop := 0<Nodal.defect (shooting X)

theorem order_flip (X : Point) : X.flip.order=X.order := by
  rw [Point.order,coordinates]
  exact Nodal.swap_invariant _

theorem order_near {X : Point} (h : X ∈ otherSet) : ∀ᶠ Y in 𝓝 X, Y.order=X.order :=
  shooting.continuous.continuousAt.eventually (Nodal.stable (u:=shooting X) h)

theorem order_component {X Y : Point} (h : X ∈ otherSet)
    (m : Y ∈ connectedComponentIn otherSet X) : Y.order=X.order := by
  have c : ContinuousOn Point.order otherSet := by
    intro U hu
    have n : ContinuousAt Point.order U :=
      continuousAt_const.congr_of_eventuallyEq (order_near hu)
    exact n.continuousWithinAt
  exact isPreconnected_connectedComponentIn.constant
    (c.mono (connectedComponentIn_subset otherSet X)) m (mem_connectedComponentIn h)

theorem order_local {X Y : Point} (h : X ∈ otherSet)
    (m : localClass Y ∈ connectedComponentIn (localPart otherSet) (localClass X)) :
    Y.order=X.order := by
  rcases (local_component other_set h Y).mp m with l|r
  · exact order_component h l
  rw [← order_flip Y]
  exact order_component h r

theorem order_total {X Y : Point} (h : X ∈ otherSet) {q w : Label}
    (m : totalClass (Y,w) ∈ connectedComponentIn (totalPart otherSet) (totalClass (X,q))) :
    Y.order=X.order := by
  rcases (total_component other_set h Y q w).mp m with l|r
  · exact order_component h l.1
  rw [← order_flip Y]
  exact order_component h r.1

theorem side_component {X Y : Point} (h : X ∈ otherSet)
    (m : Y ∈ connectedComponentIn otherSet X) : Y.above ↔ X.above := by
  have f : Continuous (fun X : Point => Nodal.defect (shooting X)) :=
    (show Continuous Nodal.defect by unfold Nodal.defect; fun_prop).comp shooting.continuous
  have ne (Z : Point) (hz : Z ∈ otherSet) : Nodal.defect (shooting Z) ≠ 0 :=
    sub_ne_zero.mpr hz
  have j := (show IsPreconnected (connectedComponentIn otherSet X) from isPreconnected_connectedComponentIn).image _ f.continuousOn
  have p := mem_image_of_mem (fun Z => Nodal.defect (shooting Z)) (mem_connectedComponentIn h)
  have q := mem_image_of_mem (fun Z => Nodal.defect (shooting Z)) m
  have forbid : (0:ℝ) ∉ (fun Z => Nodal.defect (shooting Z)) '' connectedComponentIn otherSet X := by
    rintro ⟨Z,l,e⟩
    exact ne Z (connectedComponentIn_subset _ _ l) e
  constructor
  · intro d
    by_contra n
    exact forbid (j.ordConnected.out p q ⟨le_of_not_gt n,le_of_lt d⟩)
  intro d
  by_contra n
  exact forbid (j.ordConnected.out q p ⟨le_of_not_gt n,le_of_lt d⟩)

#print axioms order_component
#print axioms order_local
#print axioms order_total
#print axioms side_component
end PC3461.Catalog
end
