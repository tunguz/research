import CatalogSheets

/- Component and closure tests for any invariant subset. No local connectedness or compactness hypotheses are needed. -/
open Set Filter Topology
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace PC3461.Catalog
open Global Negative LensTorus

variable {K g p : ℝ} {G P Q H R S : ℝ → ℝ}
    {M N : Space} {m n : ℕ} [NeZero m] [NeZero n] {q : (ZMod m)ˣ} {w : (ZMod n)ˣ}


section
variable {A : Type*} [TopologicalSpace A] (f : A → A) (h : Function.Involutive f)
    (c : Continuous f)
include c


theorem through {T : Set (Quotient (upTo f h))} (t : IsPreconnected T)
    (x : A) (p : orbit f h x ∈ T) :
    ∃ U ⊆ orbit f h ⁻¹' T, x ∈ U ∧ IsPreconnected U ∧ T ⊆ orbit f h '' U := by
  by_cases a : IsPreconnected (orbit f h ⁻¹' T)
  · exact ⟨_,Subset.rfl,p,a,by rw [(open_orbit f h c).surjective.image_preimage]⟩
  unfold IsPreconnected at a
  push Not at a
  obtain ⟨U,V,u,v,w,e,d,j⟩ := a
  rw [← not_nonempty_iff_eq_empty] at j
  rcases w (show x ∈ orbit f h ⁻¹' T from p) with g|g
  · exact ⟨_,inter_subset_left,⟨p,g⟩,one_sheet f h c t u v w e d j⟩
  exact ⟨_,inter_subset_left,⟨p,g⟩,one_sheet f h c t v u (by rwa [union_comm]) d e
    (by rwa [inter_comm V U])⟩

theorem image_component {S : Set A} (s : ∀ y, f y ∈ S ↔ y ∈ S) {x : A} (p : x ∈ S) :
    orbit f h '' connectedComponentIn S x =
      connectedComponentIn (orbit f h '' S) (orbit f h x) := by
  refine Subset.antisymm ((open_orbit f h c).continuous.continuousOn.image_connectedComponentIn_subset p) ?_
  obtain ⟨U,w,d,e,j⟩ := through f h c isPreconnected_connectedComponentIn x
    (mem_connectedComponentIn (mem_image_of_mem (orbit f h) p))
  refine j.trans (image_mono (e.subset_connectedComponentIn d ?_))
  intro y hy
  have b : y ∈ orbit f h ⁻¹' (orbit f h '' S) :=
    connectedComponentIn_subset (orbit f h '' S) (orbit f h x) (a:=orbit f h y) (w hy)
  rw [saturation] at b
  exact b.elim id ((s y).mp)

theorem same_component {S : Set A} (s : ∀ y, f y ∈ S ↔ y ∈ S) {x : A} (p : x ∈ S)
    (y : A) : orbit f h y ∈ connectedComponentIn (orbit f h '' S) (orbit f h x) ↔
    y ∈ connectedComponentIn S x ∨ f y ∈ connectedComponentIn S x := by
  rw [← image_component f h c s p]
  change y ∈ orbit f h ⁻¹' (orbit f h '' connectedComponentIn S x) ↔ _
  rw [saturation]
  rfl

theorem meets {S B : Set A} (s : ∀ y, f y ∈ S ↔ y ∈ S) (b : ∀ y, f y ∈ B ↔ y ∈ B)
    {x : A} (p : x ∈ S) :
    (closure (connectedComponentIn (orbit f h '' S) (orbit f h x)) ∩ orbit f h '' B).Nonempty ↔
    (closure (connectedComponentIn S x) ∩ B).Nonempty := by
  rw [← image_component f h c s p,orbit_closure _ _ c]
  constructor
  · rintro ⟨_,⟨y,j,rfl⟩,z,l,r⟩
    exact ⟨y,j,by rcases (fibers _ _ _ _).mp r with rfl|rfl
                  · exact l
                  exact (b y).mp l⟩
  rintro ⟨y,j,l⟩
  exact ⟨_,mem_image_of_mem _ j,mem_image_of_mem _ l⟩
end

#print axioms through
#print axioms image_component
#print axioms same_component
#print axioms meets
end PC3461.Catalog
end
