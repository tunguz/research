import Magnetization.CertificateRooted

/-!
# Root-component events for a set of open bonds

An occupied component is specified by connectedness inside and closure
under every open bond in the larger volume.
-/

namespace Magnetization.Certificate.Inner

open Finset

variable {V : Type*} [DecidableEq V]

/-- Every vertex of S can be reached from x along open bonds inside S. -/
def Joined (x : V) (S : Finset V) (B : Finset (Sym2 V)) : Prop :=
  x ∈ S ∧ ∀ U ⊆ S, x ∈ U → (∀ i ∈ U, ∀ j ∈ S, s(i,j) ∈ B → j ∈ U) → U = S

/-- The component at x in A is exactly S. -/
def Event (A : Finset V) (x : V) (S : Finset V) (B : Finset (Sym2 V)) : Prop :=
  Joined x S B ∧ S ⊆ A ∧ ∀ i ∈ S, ∀ j ∈ A, s(i,j) ∈ B → j ∈ S

omit [DecidableEq V] in
theorem Joined.mono {x : V} {S : Finset V} {B B' : Finset (Sym2 V)}
    (h : Joined x S B) (h' : B ⊆ B') : Joined x S B' :=
  ⟨h.1, fun _ hu hx hc ↦ h.2 _ hu hx (fun i hi j hj hij ↦ hc i hi j hj (h' hij))⟩

theorem Joined.subset {x : V} {A S T : Finset V} {B : Finset (Sym2 V)}
    (h : Joined x S B) (hs : S ⊆ A) (ht : Event A x T B) : S ⊆ T := by
  have he : S ∩ T = S := h.2 _ inter_subset_left (mem_inter.mpr ⟨h.1, ht.1.1⟩)
    (fun i hi j hj hij ↦ mem_inter.mpr ⟨hj, ht.2.2 i (mem_inter.mp hi).2 j (hs hj) hij⟩)
  exact he ▸ (show S ∩ T ⊆ T from inter_subset_right)

theorem Event.unique {x : V} {A S T : Finset V} {B : Finset (Sym2 V)}
    (hs : Event A x S B) (ht : Event A x T B) : S = T :=
  Subset.antisymm (hs.1.subset hs.2.1 ht) (ht.1.subset ht.2.1 hs)

theorem Joined.insert {x y : V} {S : Finset V} {B : Finset (Sym2 V)}
    (h : Joined x S B) {i : V} (hi : i ∈ S) (he : s(i,y) ∈ B) :
    Joined x (insert y S) B := by
  refine ⟨mem_insert_of_mem h.1, ?_⟩
  intro U hu hx hc
  have hsu : S ∩ U = S := h.2 _ inter_subset_left (mem_inter.mpr ⟨h.1, hx⟩)
    (fun a ha b hb hab ↦ mem_inter.mpr ⟨hb,
      hc a (mem_inter.mp ha).2 b (mem_insert_of_mem hb) hab⟩)
  have hsub : S ⊆ U := hsu ▸ (show S ∩ U ⊆ U from inter_subset_right)
  exact Subset.antisymm hu (insert_subset (hc i (hsub hi) y (mem_insert_self ..) he) hsub)

end Magnetization.Certificate.Inner
