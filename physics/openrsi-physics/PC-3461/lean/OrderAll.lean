import OrderBranches
import OrderResonance

/- Nodal order on the regular closure. A branch can meet the Kerr
family only at a resonance of that same order, whether the branch is
ordered, considered up to reversal, or lifted with a lens label. -/
open Set Metric Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 500000
noncomputable section
namespace PC3461.Catalog
open Negative
attribute [local fun_prop] analyticAt_fst analyticAt_snd AnalyticAt.prod


def Point.limitOrder (X : Point) := Nodal.index (shooting X)

variable {X Y : Point}

theorem in_closure (h : X ∈ closure otherSet) : shooting X ∈ Nodal.regularClosure :=
  map_mem_closure shooting.continuous h (show MapsTo shooting otherSet Nodal.live from fun _ i => i)

theorem order_agrees (h : X ∈ otherSet) : X.limitOrder=X.order :=
  Nodal.index_live (u:=shooting X) h

theorem order_reflected (h : X ∈ closure otherSet) : X.flip.limitOrder=X.limitOrder := by
  rw [Point.limitOrder,coordinates]
  exact Nodal.index_reverse (in_closure h)

theorem unique_limit_order (h : X ∈ closure otherSet) :
    Nodal.Resonant (shooting X) X.limitOrder ∧
      ∀ᶠ Y in 𝓝 X, Y ∈ otherSet → Y.order=X.limitOrder :=
  ⟨(Nodal.limit_obstruction (in_closure h)).1,(shooting.continuous.tendsto X).eventually
    (Nodal.limit_obstruction (in_closure h)).2⟩

theorem closure_component_order (h : X ∈ closure otherSet)
    (m : Y ∈ connectedComponentIn (closure otherSet) X) : Y.limitOrder=X.limitOrder := by
  have c : ContinuousOn Point.limitOrder (closure otherSet) := by
    intro U hu
    apply continuousWithinAt_const.congr_of_eventuallyEq _ (show U.limitOrder=U.limitOrder from rfl)
    have j := (shooting.continuous.tendsto U).eventually (Nodal.index_near (in_closure hu))
    filter_upwards [j.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with V v i
    exact v (in_closure i)
  exact isPreconnected_connectedComponentIn.constant
    (c.mono (connectedComponentIn_subset _ _)) m (mem_connectedComponentIn h)

theorem order_closure (h : X ∈ otherSet) (m : Y ∈ closure (connectedComponentIn otherSet X)) :
    Y ∈ closure otherSet ∧ Y.limitOrder=X.order := by
  have j := closure_mono (connectedComponentIn_subset otherSet X)
  have l := mem_connectedComponentIn h
  have i := isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
    (subset_closure l) j m
  exact ⟨j m,(closure_component_order (subset_closure h) i).trans (order_agrees h)⟩

theorem order_closure_local (h : X ∈ otherSet)
    (m : localClass Y ∈ closure (connectedComponentIn (localPart otherSet) (localClass X))) :
    Y ∈ closure otherSet ∧ Y.limitOrder=X.order := by
  change orbit _ Point.twice Y ∈ closure
    (connectedComponentIn (orbit _ Point.twice '' otherSet) (orbit _ Point.twice X)) at m
  rw [← image_component _ Point.twice continuous_flip other_set h,orbit_closure _ Point.twice continuous_flip] at m
  obtain ⟨U,u,e⟩ := m
  obtain ⟨b,r⟩ := order_closure h u
  rcases (fibers _ _ _ _).mp e with rfl|v
  · exact ⟨b,r⟩
  have i := map_mem_closure continuous_flip b
    (show MapsTo Point.flip otherSet otherSet from fun x j => (other_set x).mpr j)
  rw [v,Point.twice] at i
  rw [v,order_reflected i] at r
  exact ⟨i,r⟩

theorem order_closure_total (h : X ∈ otherSet) {q w : Label}
    (m : totalClass (Y,w) ∈ closure
      (connectedComponentIn (totalPart otherSet) (totalClass (X,q)))) :
    Y ∈ closure otherSet ∧ Y.limitOrder=X.order := by
  change orbit _ exchange_twice (Y,w) ∈ closure
    (connectedComponentIn (orbit _ exchange_twice '' labelled otherSet)
      (orbit _ exchange_twice (X,q))) at m
  have t : (X,q) ∈ labelled otherSet := h
  rw [← image_component _ exchange_twice continuous_exchange
    (S:=labelled otherSet) (fun z => other_set z.1) t,orbit_closure _ _ continuous_exchange] at m
  obtain ⟨Z,u,e⟩ := m
  rw [labels h q] at u
  have d := image_closure_subset_closure_image continuous_fst (mem_image_of_mem Prod.fst u)
  rw [image_image,image_id'] at d
  obtain ⟨b,r⟩ := order_closure h d
  rcases (fibers _ _ _ _).mp e with rfl|v
  · exact ⟨b,r⟩
  have i := map_mem_closure continuous_flip b
    (show MapsTo Point.flip otherSet otherSet from fun x j => (other_set x).mpr j)
  have f : Z.1=Y.flip := congrArg Prod.fst v
  rw [f,Point.twice] at i
  rw [f,order_reflected i] at r
  exact ⟨i,r⟩

theorem attachment_order (h : X ∈ otherSet) (q w : Label)
    (m : Y ∈ closure (connectedComponentIn otherSet X) ∨
      localClass Y ∈ closure (connectedComponentIn (localPart otherSet) (localClass X)) ∨
      totalClass (Y,w) ∈ closure
        (connectedComponentIn (totalPart otherSet) (totalClass (X,q)))) :
    Nodal.Resonant (shooting Y) X.order ∧ ∀ᶠ Z in 𝓝 Y, Z ∈ otherSet → Z.order=X.order := by
  have b := m.elim (order_closure h) (fun e => e.elim (order_closure_local h)
    (order_closure_total h))
  rw [← b.2]
  exact unique_limit_order b.1

#print axioms unique_limit_order
#print axioms closure_component_order
#print axioms order_closure
#print axioms order_closure_local
#print axioms order_closure_total
#print axioms attachment_order
end PC3461.Catalog
end
