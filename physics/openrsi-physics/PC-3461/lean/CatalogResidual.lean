import CatalogCounts

/- No sequence from the union of detached components can approach a Kerr geometry. The two attached components of a given order join along their full common boundary. -/
open Set Filter Topology
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace PC3461.Catalog
open Global Negative LensTorus

variable {K g p : ℝ} {G P Q H R S : ℝ → ℝ}
    {M N : Space} {m n : ℕ} [NeZero m] [NeZero n] {q : (ZMod m)ˣ} {w : (ZMod n)ˣ}


variable {X Y : Point} {n : ℕ}

def residual := {X : Point | X ∈ otherSet ∧ ¬meetsKerr X}
def signedOrder (n : ℕ) (i : Prop) := {X : Point | X ∈ side i ∧ X.order=n}

theorem no_residual_near (p : Y.onKerr) :
    ∀ᶠ Z in 𝓝 Y, Z ∈ otherSet → meetsKerr Z := by
  by_cases d : Y ∈ closure otherSet
  · have j : Y ∈ affineMode Y.limitOrder := ⟨p,(unique_limit_order d).1⟩
    have a (i : Prop) : ∀ᶠ Z in 𝓝 Y, Z ∈ side i → meetsKerr Z := by
      obtain ⟨X,_,_,l,w⟩ := collar j i
      filter_upwards [w] with Z z
      intro h
      exact ⟨Y,by rw [← connectedComponentIn_eq (z h)]; exact l,p⟩
    filter_upwards [a True,a False] with Z f g
    intro h
    by_cases i : Z.above
    · exact f ⟨h,iff_of_true i trivial⟩
    exact g ⟨h,iff_of_false i id⟩
  filter_upwards [isClosed_closure.isOpen_compl.mem_nhds d] with Z z
  exact fun h => (z (subset_closure h)).elim

theorem residual_avoids : Disjoint (closure residual) KerrSet := by
  rw [Set.disjoint_left]
  intro Y h p
  obtain ⟨Z,z,i⟩ := ((mem_closure_iff_frequently.mp h).and_eventually (no_residual_near p)).exists
  exact z.2 (i z.1)

theorem signed_criterion (n : ℕ) (i : Prop) :
    Disjoint (signedOrder n i) residual ↔ IsConnected (signedOrder n i) := by
  obtain ⟨X,h,u,k⟩ := adjacent_exists n i
  have x : X ∈ signedOrder n i := ⟨h,u⟩
  constructor
  · intro d
    have e : signedOrder n i = connectedComponentIn otherSet X := by
      ext Y
      constructor
      · intro y
        have m : meetsKerr Y := by
          by_contra l
          exact Set.disjoint_left.mp d y ⟨y.1.1,l⟩
        exact (adjacent_iff h.1 k y.1.1).mpr ⟨m,y.2.trans u.symm,y.1.2.trans h.2.symm⟩
      intro a
      exact ⟨⟨connectedComponentIn_subset _ _ a,(side_component h.1 a).trans h.2⟩,
        (order_component h.1 a).trans u⟩
    exact ⟨⟨X,x⟩,by rw [e]; exact isPreconnected_connectedComponentIn⟩
  intro s
  rw [Set.disjoint_left]
  intro Y y f
  have d := s.2.subset_connectedComponentIn x (F:=otherSet) (fun _ z => z.1.1) y
  exact f.2 ((adjacent_iff h.1 k f.1).mp d).1

theorem in_component_closure (p : X ∈ attachedAt n) :
    closure (connectedComponentIn otherSet X) = connectedComponentIn otherSet X ∪ affineMode n := by
  have l := all_attachments p.1 p.2.2
  rw [p.2.1] at l
  refine Set.Subset.antisymm ?_ (union_subset subset_closure (l ▸ inter_subset_left))
  intro Y y
  by_cases b : Y.onKerr
  · exact .inr (l ▸ (show Y ∈ closure (connectedComponentIn otherSet X) ∩ KerrSet from ⟨y,b⟩))
  left
  have e : IsPreconnected (insert Y (connectedComponentIn otherSet X)) :=
    isPreconnected_connectedComponentIn.subset_closure (subset_insert _ _)
      (insert_subset y subset_closure)
  exact e.subset_connectedComponentIn (mem_insert_of_mem _ (mem_connectedComponentIn p.1))
    (insert_subset b (connectedComponentIn_subset _ _)) (mem_insert _ _)

theorem joined (n : ℕ) :
    IsConnected (closure (attachedAt n)) ∧ closure (attachedAt n) = attachedAt n ∪ affineMode n := by
  obtain ⟨X,p,Y,q,i,j⟩ := signed_pair n
  have e : attachedAt n = connectedComponentIn otherSet X ∪ connectedComponentIn otherSet Y := by
    have f {Z W : Point} (z : Z ∈ attachedAt n) (h : W ∈ connectedComponentIn otherSet Z) :
        W ∈ attachedAt n := by
      have u := connectedComponentIn_subset _ _ h
      exact ⟨u,(order_component z.1 h).trans z.2.1,((adjacent_iff z.1 z.2.2 u).mp h).1⟩
    refine Set.Subset.antisymm ?_ (union_subset (fun _ h => f p h) (fun _ h => f q h))
    intro W w
    by_cases h : W.above
    · exact .inl ((attached_ordinary p w).mpr (iff_of_true h i))
    exact .inr ((attached_ordinary q w).mpr (iff_of_false h j))
  rw [e,closure_union]
  constructor
  · obtain ⟨Z,z⟩ := (curve_connected n).1
    apply IsConnected.union
    · rw [in_component_closure p,in_component_closure q]
      exact ⟨Z,.inr z,.inr z⟩
    · exact IsConnected.closure ⟨⟨X,mem_connectedComponentIn p.1⟩,isPreconnected_connectedComponentIn⟩
    exact IsConnected.closure ⟨⟨Y,mem_connectedComponentIn q.1⟩,isPreconnected_connectedComponentIn⟩
  rw [in_component_closure p,in_component_closure q]
  ext
  simp only [mem_union]
  tauto


#print axioms no_residual_near
#print axioms residual_avoids
#print axioms signed_criterion
#print axioms in_component_closure
#print axioms joined
end PC3461.Catalog
end
