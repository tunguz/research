import Ising.Shared.Foundations.Prelude

/-!
# The occupied component at a distinguished site

The intersection of all subsets closed under occupied adjacency and containing
the root is itself closed. Minimality gives connectedness and uniqueness.
-/

namespace Magnetization.Certificate.Inner

open Finset

variable {V : Type*} (G : SimpleGraph V)

/-- A finite set containing the root, with no proper closed subset containing it. -/
def Rooted (x : V) (S : Finset V) : Prop :=
  x ∈ S ∧ ∀ U ⊆ S, x ∈ U → (∀ i ∈ U, ∀ j ∈ S, G.Adj i j → j ∈ U) → U = S

/-- A configuration containing the root has exactly one root component.
The closure condition on this component excludes edges to all other occupied sites. -/
theorem unique_rooted (T : Finset V) {x : V} (hx : x ∈ T) :
    ∃! S : Finset V, Rooted G x S ∧ S ⊆ T ∧ ∀ i ∈ S, ∀ j ∈ T, G.Adj i j → j ∈ S := by
  classical
  let closed (U : Finset V) := ∀ i ∈ U, ∀ j ∈ T, G.Adj i j → j ∈ U
  let S := T.filter fun v ↦ ∀ U : Finset V, x ∈ U → closed U → v ∈ U
  have hxS : x ∈ S := mem_filter.mpr ⟨hx, fun _ hu _ ↦ hu⟩
  have hST : S ⊆ T := filter_subset _ _
  have hmin (U : Finset V) (hu : x ∈ U) (hc : closed U) : S ⊆ U :=
    fun _ hv ↦ (mem_filter.mp hv).2 U hu hc
  have hcl : closed S := by
    intro i hi j hj hij
    exact mem_filter.mpr ⟨hj, fun U hu hc ↦ hc i (hmin U hu hc hi) j hj hij⟩
  refine ⟨S, ⟨⟨hxS, ?_⟩, hST, hcl⟩, ?_⟩
  · intro U hUS hu hc
    exact Subset.antisymm hUS (hmin U hu fun i hi j hj hij ↦
      hc i hi j (hcl i (hUS hi) j hj hij) hij)
  · rintro U ⟨⟨hu, hr⟩, hUT, hc⟩
    exact (hr S (hmin U hu hc) hxS fun i hi j hj hij ↦ hcl i hi j (hUT hj) hij).symm

end Magnetization.Certificate.Inner
