import CatalogAdjacent

/- Each side has precisely one component meeting the Kerr family per order. Such a component accumulates on the full Kerr curve of its order. -/
open Set Filter Topology
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace PC3461.Catalog
open Global Negative LensTorus

variable {K g p : ℝ} {G P Q H R S : ℝ → ℝ}
    {M N : Space} {m n : ℕ} [NeZero m] [NeZero n] {q : (ZMod m)ˣ} {w : (ZMod n)ˣ}


open Bifurcation Match Metric

variable {X Y Z : Point} {i : Prop} {b t : ℝ} {B : ℝ × ℝ → ℝ}

variable {n : ℕ}

/-- Affine attachment is locally constant along the mode curve. -/
theorem nearby_attachment (j : Y ∈ affineMode n) (p : X ∈ otherSet)
    (l : Y ∈ closure (connectedComponentIn otherSet X)) :
    ∀ᶠ Z in 𝓝 Y, Z ∈ affineMode n → Z ∈ closure (connectedComponentIn otherSet X) := by
  filter_upwards [(nearby_side j p l).eventually_nhds] with U k
  intro v
  refine mem_closure_iff_frequently.mpr ?_
  exact ((mem_closure_iff_frequently.mp (side_closure v X.above)).and_eventually k).mono
    fun _ h => h.2 h.1

theorem entire_curve (j : Y ∈ affineMode n) (p : X ∈ otherSet)
    (l : Y ∈ closure (connectedComponentIn otherSet X)) :
    affineMode n ⊆ closure (connectedComponentIn otherSet X) := by
  intro Z z
  let S := closure (connectedComponentIn otherSet X)
  suffices h : Y ∈ S ↔ Z ∈ S from h.mp l
  apply (curve_connected n).2.induction₂ (fun U V => U ∈ S ↔ V ∈ S) _
    (fun _ _ _ _ _ _ a b => Iff.trans a b) (fun _ _ _ _ a => Iff.symm a) j z
  intro U u
  by_cases d : U ∈ S
  · filter_upwards [self_mem_nhdsWithin,
      (nearby_attachment u p d).filter_mono (nhdsWithin_le_nhds (s:=affineMode n))] with V g h
    exact iff_of_true d (h g)
  filter_upwards [(show Sᶜ ∈ 𝓝[affineMode n] U from
    mem_nhdsWithin_of_mem_nhds (isClosed_closure.isOpen_compl.mem_nhds d))] with V g
  exact iff_of_false d g

def meetsKerr (X : Point) := (closure (connectedComponentIn otherSet X) ∩ KerrSet).Nonempty

theorem all_attachments (p : X ∈ otherSet) (k : meetsKerr X) :
    closure (connectedComponentIn otherSet X) ∩ KerrSet = affineMode X.order := by
  have sub : closure (connectedComponentIn otherSet X) ∩ KerrSet ⊆ affineMode X.order :=
    fun Y h => ⟨h.2,(attachment_order p
      (tag (1 : (ZMod 1)ˣ)) (tag (1 : (ZMod 1)ˣ)) (.inl h.1)).1⟩
  obtain ⟨Y,y⟩ := k
  exact Set.Subset.antisymm sub (fun _ h => ⟨entire_curve (sub y) p y.1 h,h.1⟩)

theorem adjacent_exists (n : ℕ) (i : Prop) :
    ∃ X ∈ side i, X.order=n ∧ meetsKerr X := by
  obtain ⟨Y,j⟩ := (curve_connected n).nonempty
  obtain ⟨X,p,d,l,_⟩ := collar j i
  exact ⟨X,p,d,Y,l,j.1⟩

theorem adjacent_iff (p : X ∈ otherSet) (k : meetsKerr X) (q : Y ∈ otherSet) :
    Y ∈ connectedComponentIn otherSet X ↔
      meetsKerr Y ∧ Y.order=X.order ∧ (Y.above ↔ X.above) := by
  constructor
  · intro r
    exact ⟨show meetsKerr Y by unfold meetsKerr; rw [← connectedComponentIn_eq r]; exact k,
      order_component p r,side_component p r⟩
  rintro ⟨h,g,a⟩
  obtain ⟨Z,j⟩ := (curve_connected X.order).nonempty
  have u := (all_attachments p k).symm ▸ j
  have v := all_attachments q h
  rw [g] at v
  exact collar_unique j p (show Z ∈ closure (connectedComponentIn otherSet X) from
    (show Z ∈ closure (connectedComponentIn otherSet X) ∩ KerrSet from u).1) ⟨q,a⟩
    (show Z ∈ closure (connectedComponentIn otherSet Y) ∩ KerrSet from v.symm ▸ j).1

theorem residual_closed (p : X ∈ otherSet) (k : ¬meetsKerr X) :
    IsClosed (connectedComponentIn otherSet X) := by
  apply isClosed_of_closure_subset
  have h : closure (connectedComponentIn otherSet X) ⊆ otherSet :=
    fun Y y a => k ⟨Y,y,a⟩
  exact isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
    (subset_closure (mem_connectedComponentIn p)) h


#print axioms nearby_attachment
#print axioms entire_curve
#print axioms all_attachments
#print axioms adjacent_exists
#print axioms adjacent_iff
#print axioms residual_closed
end PC3461.Catalog
end
