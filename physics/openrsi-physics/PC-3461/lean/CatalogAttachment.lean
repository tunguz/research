import CatalogLabelTopology

/- Local and global connected components and the exact equivalence of the questions about disjointness of branch closures from Kerr. -/
open Set Filter Topology
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace PC3461.Catalog
open Global Negative LensTorus

variable {K g p : ℝ} {G P Q H R S : ℝ → ℝ}
    {M N : Space} {m n : ℕ} [NeZero m] [NeZero n] {q : (ZMod m)ˣ} {w : (ZMod n)ˣ}


abbrev localClass := Quotient.mk unordered
abbrev totalClass := Quotient.mk synchronized

def localPart (S : Set Point) := localClass '' S
def totalPart (S : Set Point) := totalClass '' labelled S

theorem local_component {S : Set Point} (s : ∀ Y, Y.flip ∈ S ↔ Y ∈ S)
    {X : Point} (p : X ∈ S) (Y : Point) :
    localClass Y ∈ connectedComponentIn (localPart S) (localClass X) ↔
    Y ∈ connectedComponentIn S X ∨ Y.flip ∈ connectedComponentIn S X :=
  same_component _ Point.twice continuous_flip s p Y

theorem total_component {S : Set Point} (s : ∀ Y, Y.flip ∈ S ↔ Y ∈ S)
    {X : Point} (p : X ∈ S) (Y : Point) (q w : Label) :
    totalClass (Y,w) ∈ connectedComponentIn (totalPart S) (totalClass (X,q)) ↔
      (Y ∈ connectedComponentIn S X ∧ w=q) ∨ (Y.flip ∈ connectedComponentIn S X ∧ w.inverse=q) := by
  exact (same_component _ exchange_twice continuous_exchange (S:=labelled S) (fun y => s y.1)
    (x:=(X,q)) p (Y,w)).trans
      (or_congr (member_label p Y q w) (member_label p Y.flip q w.inverse))

theorem labelled_meets (S B : Set Point) (q : Label) :
    (closure ((fun Y => (Y,q)) '' S) ∩ labelled B).Nonempty ↔ (closure S ∩ B).Nonempty := by
  constructor
  · rintro ⟨a,h,l⟩
    have k := image_closure_subset_closure_image continuous_fst (mem_image_of_mem Prod.fst h)
    rw [image_image] at k
    exact ⟨a.1,by simpa only [image_id'] using k,l⟩
  rintro ⟨y,h,l⟩
  exact ⟨(y,q),image_closure_subset_closure_image
    (show Continuous (fun Y : Point => (Y,q)) from continuous_id.prodMk continuous_const)
    (mem_image_of_mem _ h),l⟩

def KerrSet : Set Point := {X | X.onKerr}
def otherSet := KerrSetᶜ

theorem attachment {S : Set Point} (s : ∀ Y, Y.flip ∈ S ↔ Y ∈ S)
    {X : Point} (p : X ∈ S) (q : Label) :
    ((closure (connectedComponentIn (localPart S) (localClass X)) ∩ localPart KerrSet).Nonempty ↔
      (closure (connectedComponentIn S X) ∩ KerrSet).Nonempty) ∧
    ((closure (connectedComponentIn (totalPart S) (totalClass (X,q))) ∩ totalPart KerrSet).Nonempty ↔
      (closure (connectedComponentIn S X) ∩ KerrSet).Nonempty) := by
  refine ⟨meets _ Point.twice continuous_flip s (B:=KerrSet) Point.invariant p,?_⟩
  have k := meets _ exchange_twice continuous_exchange (S:=labelled S) (fun y => s y.1)
    (B:=labelled KerrSet) (fun y => y.1.invariant) (x:=(X,q)) p
  rw [labels p q] at k
  exact k.trans (labelled_meets _ _ _)

theorem other_set (Y : Point) : Y.flip ∈ otherSet ↔ Y ∈ otherSet :=
  not_congr Y.invariant

theorem detached_iff {X : Point} (p : ¬X.onKerr) (q : Label) :
    (Disjoint (closure (connectedComponentIn (localPart otherSet) (localClass X))) (localPart KerrSet) ↔
      Disjoint (closure (connectedComponentIn otherSet X)) KerrSet) ∧
    (Disjoint (closure (connectedComponentIn (totalPart otherSet) (totalClass (X,q)))) (totalPart KerrSet) ↔
      Disjoint (closure (connectedComponentIn otherSet X)) KerrSet) := by
  obtain ⟨h,l⟩ := attachment other_set (X:=X) p q
  simp only [Set.disjoint_iff_inter_eq_empty,← not_nonempty_iff_eq_empty,h,l,and_self]


#print axioms local_component
#print axioms total_component
#print axioms labelled_meets
#print axioms attachment
#print axioms other_set
#print axioms detached_iff
end PC3461.Catalog
end
