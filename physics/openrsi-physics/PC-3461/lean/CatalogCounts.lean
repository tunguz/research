import CatalogAttached

/- Exact counts of components whose closures meet Kerr. The order n starts at zero. The lens order m starts at one. -/
open Set Filter Topology
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace PC3461.Catalog
open Global Negative LensTorus

variable {K g p : ℝ} {G P Q H R S : ℝ → ℝ}
    {M N : Space} {m n : ℕ} [NeZero m] [NeZero n] {q : (ZMod m)ˣ} {w : (ZMod n)ˣ}


variable {X Y : Point} {n m : ℕ} [NeZero m]

theorem ordered_count (n : ℕ) : (orderedBranches n).ncard=2 := by
  obtain ⟨X,p,Y,q,i,j⟩ := signed_pair n
  rw [orderedBranches,branch_range p q i j (fun _ _ _ _ k => connectedComponentIn_eq k)]
  apply Set.ncard_pair
  intro h
  have a := mem_connectedComponentIn p.1
  rw [h] at a
  exact j ((attached_ordinary q p).mp a |>.mp i)

theorem patch_count (n : ℕ) :
    (patchBranches n).ncard=if Even n then 1 else 2 := by
  obtain ⟨X,p,Y,q,i,j⟩ := signed_pair n
  rw [patchBranches,branch_range p q i j ?_]
  · by_cases e : Even n
    · have a := connectedComponentIn_eq ((attached_local p q).mpr (.inl e))
      simp [e,a]
    rw [ite_eq_right e]
    apply Set.ncard_pair
    intro h
    have a := mem_connectedComponentIn (mem_image_of_mem localClass q.1)
    change localClass Y ∈ connectedComponentIn (localPart otherSet) (localClass Y) at a
    rw [← h] at a
    exact j ((((attached_local p q).mp a).resolve_left e).mpr i)
  intro A ha W _ m
  exact connectedComponentIn_eq ((local_component other_set ha.1 W).mpr (.inl m))

theorem lifts_in (p : X ∈ attachedAt n) (q : Y ∈ attachedAt n)
    (e : Even n ∨ (Y.above ↔ X.above)) : above otherSet Y m ⊆ above otherSet X m := by
  rintro _ ⟨r,rfl⟩
  obtain ⟨_,⟨w,rfl⟩,h⟩ := (exhaust other_set p.1 Y r).mp ((attached_local p q).mpr e)
  exact ⟨w,connectedComponentIn_eq h⟩

theorem even_global (p : X ∈ attachedAt n) (e : Even n) :
    globalBranches n m = above otherSet X m := by
  ext U
  exact ⟨fun ⟨_,q,k⟩ => lifts_in p q (.inl e) k,fun h => ⟨X,p,h⟩⟩

theorem both_global (p : X ∈ attachedAt n) (q : Y ∈ attachedAt n) (i : X.above) (j : ¬Y.above) :
    globalBranches n m = above otherSet X m ∪ above otherSet Y m := by
  ext U
  constructor
  · rintro ⟨Z,r,z⟩
    by_cases l : Z.above
    · exact .inl (lifts_in p r (.inr (iff_of_true l i)) z)
    exact .inr (lifts_in q r (.inr (iff_of_false j l).symm) z)
  exact fun h => h.elim (fun a => ⟨X,p,a⟩) (fun a => ⟨Y,q,a⟩)

theorem odd_disjoint (p : X ∈ attachedAt n) (q : Y ∈ attachedAt n)
    (i : X.above) (j : ¬Y.above) (e : Odd n) :
    Disjoint (above otherSet X m) (above otherSet Y m) := by
  rw [Set.disjoint_left]
  rintro _ ⟨r,rfl⟩ ⟨w,h⟩
  have a : totalClass (X,tag r) ∈ branch otherSet X r := mem_connectedComponentIn
    (mem_image_of_mem totalClass (show (X,tag r) ∈ labelled otherSet from p.1))
  rw [← h] at a
  exact j ((odd_side_total q.1 (q.2.1.symm ▸ e) a).mp i)

theorem global_count (n m : ℕ) [NeZero m] :
    (globalBranches n m).ncard =
    if Even n then m.totient else m.totient + Nat.card {q : (ZMod m)ˣ // q^2=1} := by
  obtain ⟨X,p,Y,q,i,j⟩ := signed_pair n
  by_cases e : Even n
  · rw [ite_eq_left e,even_global p e]
    exact (attached_lifts p m).1 e
  have h := Nat.not_even_iff_odd.mp e
  rw [ite_eq_right e,both_global p q i j,Set.ncard_union_eq (odd_disjoint p q i j h)
    (Set.finite_range _) (Set.finite_range _)]
  have a := (attached_lifts p m).2 h
  have b := (attached_lifts q m).2 h
  omega

theorem attached_counts (n m : ℕ) [NeZero m] :
    (orderedBranches n).ncard=2 ∧
    (patchBranches n).ncard=(if Even n then 1 else 2) ∧
    (globalBranches n m).ncard =
      (if Even n then m.totient else m.totient + Nat.card {q : (ZMod m)ˣ // q^2=1}) :=
  ⟨ordered_count n,patch_count n,global_count n m⟩

#print axioms ordered_count
#print axioms patch_count
#print axioms lifts_in
#print axioms even_global
#print axioms both_global
#print axioms odd_disjoint
#print axioms global_count
#print axioms attached_counts
end PC3461.Catalog
end
