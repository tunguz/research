import CatalogCurve

/- Local isometry preserves the two components in odd order and identifies them in even order. Global isometry also inverts the lens residue. -/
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

def attachedAt (n : ℕ) : Set Point := {X | X ∈ otherSet ∧ X.order=n ∧ meetsKerr X}

theorem attached_ordinary (p : X ∈ attachedAt n) (q : Y ∈ attachedAt n) :
    Y ∈ connectedComponentIn otherSet X ↔ (Y.above ↔ X.above) := by
  rw [adjacent_iff p.1 p.2.2 q.1,and_iff_right q.2.2,and_iff_right (q.2.1.trans p.2.1.symm)]

theorem attached_flip (p : X ∈ attachedAt n) : X.flip ∈ attachedAt n := by
  have j := (other_set _).mpr p.1
  obtain ⟨Y,h,t⟩ := p.2.2
  have a : MapsTo Point.flip (connectedComponentIn otherSet X)
      (connectedComponentIn otherSet X.flip) := by
    refine Set.mapsTo_iff_image_subset.mpr
      ((isPreconnected_connectedComponentIn.image _ continuous_flip.continuousOn).subset_connectedComponentIn
      (mem_image_of_mem Point.flip (mem_connectedComponentIn p.1)) ?_)
    rintro _ ⟨U,z,rfl⟩
    exact (other_set U).mpr (connectedComponentIn_subset _ _ z)
  exact ⟨j,(order_flip _).trans p.2.1,Y.flip,map_mem_closure continuous_flip h a,Y.invariant.mpr t⟩

theorem attached_symmetric (p : X ∈ attachedAt n) :
    X.flip ∈ connectedComponentIn otherSet X ↔ Odd n := by
  rw [attached_ordinary p (attached_flip p),Iff.comm (a:=X.flip.above) (b:=X.above),parity p.1,p.2.1]

theorem attached_local (p : X ∈ attachedAt n) (q : Y ∈ attachedAt n) :
    localClass Y ∈ connectedComponentIn (localPart otherSet) (localClass X) ↔
      Even n ∨ (Y.above ↔ X.above) := by
  constructor
  · intro d
    rcases Nat.even_or_odd n with e|e
    · exact .inl e
    exact .inr (odd_side_local p.1 (p.2.1.symm ▸ e) d)
  rw [local_component other_set p.1 Y,attached_ordinary p q,attached_ordinary p (attached_flip q)]
  rintro (d|d)
  · have g : ¬(Y.above ↔ Y.flip.above) :=
      fun u => Nat.not_even_iff_odd.mpr ((parity q.1).mp u) (q.2.1.symm ▸ d)
    tauto
  exact .inl d

theorem attached_lifts (p : X ∈ attachedAt n) (m : ℕ) [NeZero m] :
    (Even n → (above otherSet X m).ncard=m.totient) ∧
    (Odd n → 2*(above otherSet X m).ncard=m.totient + Nat.card {q : (ZMod m)ˣ // q^2=1}) :=
  ⟨fun d => even_labels p.1 (p.2.1.symm ▸ d),fun d => stable other_set p.1 ((attached_symmetric p).mpr d)⟩

theorem signed_pair (n : ℕ) : ∃ X ∈ attachedAt n, ∃ Y ∈ attachedAt n, X.above ∧ ¬Y.above := by
  obtain ⟨X,p,l,q⟩ := adjacent_exists n True
  obtain ⟨Y,r,c,m⟩ := adjacent_exists n False
  exact ⟨X,⟨p.1,l,q⟩,Y,⟨r.1,c,m⟩,p.2.mpr trivial,r.2.mp⟩

def orderedBranches (n : ℕ) := (connectedComponentIn otherSet) '' attachedAt n
def patchBranches (n : ℕ) :=
  (fun X => connectedComponentIn (localPart otherSet) (localClass X)) '' attachedAt n
def globalBranches (n m : ℕ) [NeZero m] :=
  {U | ∃ X ∈ attachedAt n, U ∈ above otherSet X m}

theorem branch_range {α : Type*} {f : Point → α} (p : X ∈ attachedAt n) (q : Y ∈ attachedAt n)
    (i : X.above) (j : ¬Y.above)
    (e : ∀ Z ∈ attachedAt n, ∀ W ∈ attachedAt n,
      W ∈ connectedComponentIn otherSet Z → f Z=f W) :
    f '' attachedAt n = {f X,f Y} := by
  ext a
  constructor
  · rintro ⟨W,w,rfl⟩
    by_cases l : W.above
    · exact .inl (e W w X p ((attached_ordinary w p).mpr (iff_of_true i l)))
    exact .inr (e W w Y q ((attached_ordinary w q).mpr (iff_of_false j l)))
  rintro (rfl|z)
  · exact mem_image_of_mem _ p
  rw [show a=f Y from z]
  exact mem_image_of_mem _ q


#print axioms attached_ordinary
#print axioms attached_flip
#print axioms attached_symmetric
#print axioms attached_local
#print axioms attached_lifts
#print axioms signed_pair
#print axioms branch_range
end PC3461.Catalog
end
