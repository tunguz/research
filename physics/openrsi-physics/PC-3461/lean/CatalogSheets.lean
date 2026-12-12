import CatalogOrbitSpace

/- A disconnected inverse image of a connected set under the reversal quotient separates into two connected sheets, even for noncompact sets with singularities. -/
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


theorem separated_image {T : Set (Quotient (upTo f h))} (t : IsPreconnected T)
    {U V : Set A} (u : IsOpen U) (v : IsOpen V) (cover : orbit f h ⁻¹' T ⊆ U ∪ V)
    (hit : (orbit f h ⁻¹' T ∩ U).Nonempty)
    (sep : ¬(orbit f h ⁻¹' T ∩ (U ∩ V)).Nonempty) : T ⊆ orbit f h '' U := by
  have a := (open_orbit f h c).isOpenMap U u
  have b := (proper_orbit f h c).isClosedMap Vᶜ v.isClosed_compl
  have e (x) (j : x ∈ T) : x ∈ orbit f h '' U ↔ x ∈ orbit f h '' Vᶜ := by
    constructor
    · rintro ⟨y,k,rfl⟩
      exact ⟨y,fun d => sep ⟨y,j,k,d⟩,rfl⟩
    rintro ⟨y,k,rfl⟩
    exact ⟨y,(cover (show y ∈ orbit f h ⁻¹' T from j)).resolve_right k,rfl⟩
  intro x j
  by_contra w
  obtain ⟨y,hy,d⟩ := hit
  have l : T ⊆ orbit f h '' U ∪ (orbit f h '' Vᶜ)ᶜ := by
    intro z hz
    by_cases k : z ∈ orbit f h '' Vᶜ
    exact .inl ((e z hz).mpr k)
    exact .inr k
  obtain ⟨z,g,i,r⟩ := t _ _ a b.isOpen_compl l ⟨_,hy,mem_image_of_mem _ d⟩
    ⟨x,j,fun m => w ((e _ j).mpr m)⟩
  exact r ((e _ g).mp i)

theorem one_sheet {T : Set (Quotient (upTo f h))} (t : IsPreconnected T)
    {U V : Set A} (u : IsOpen U) (v : IsOpen V) (cover : orbit f h ⁻¹' T ⊆ U ∪ V)
    (hit : (orbit f h ⁻¹' T ∩ U).Nonempty)
    (other : (orbit f h ⁻¹' T ∩ V).Nonempty)
    (sep : ¬(orbit f h ⁻¹' T ∩ (U ∩ V)).Nonempty) :
    IsPreconnected (orbit f h ⁻¹' T ∩ U) ∧ T ⊆ orbit f h '' (orbit f h ⁻¹' T ∩ U) := by
  have a := separated_image f h c t u v cover hit sep
  have b := separated_image f h c t v u (by rwa [union_comm]) other (by rwa [inter_comm V U])
  have inj (x y : A) (hx : x ∈ U) (hy : y ∈ U)
      (g : orbit f h x ∈ T) (k : orbit f h y = orbit f h x) : y = x := by
    obtain ⟨z,l,r⟩ := b g
    rcases (fibers _ _ z x).mp r with rfl|rfl
    · exact (sep ⟨_,g,hx,l⟩).elim
    rcases (fibers _ _ y x).mp k with j|j
    · exact j
    exact (sep ⟨y,show orbit f h y ∈ T from k.symm ▸ g,hy,by rwa [j]⟩).elim
  refine ⟨?_,fun x j => ?_⟩
  · rintro C D oc od l ⟨x,⟨g,hx⟩,u₁⟩ ⟨y,⟨j,hy⟩,u₂⟩
    have q := (open_orbit f h c).isOpenMap
    have w : T ⊆ orbit f h '' (U ∩ C) ∪ orbit f h '' (U ∩ D) := by
      intro z hz
      obtain ⟨p,hp,rfl⟩ := a hz
      rcases l (show p ∈ orbit f h ⁻¹' T ∩ U from ⟨hz,hp⟩) with i|i
      exact .inl ⟨p,⟨hp,i⟩,rfl⟩
      exact .inr ⟨p,⟨hp,i⟩,rfl⟩
    obtain ⟨z,hz,⟨p,⟨hp,i⟩,rfl⟩,r,⟨hr,m⟩,eq⟩ := t _ _ (q _ (u.inter oc)) (q _ (u.inter od)) w
      ⟨_,g,x,⟨hx,u₁⟩,rfl⟩ ⟨_,j,y,⟨hy,u₂⟩,rfl⟩
    exact ⟨p,⟨hz,hp⟩,i,inj p r hp hr hz eq ▸ m⟩
  obtain ⟨y,r,rfl⟩ := a j
  exact ⟨y,⟨j,r⟩,rfl⟩
end

#print axioms separated_image
#print axioms one_sheet
end PC3461.Catalog
end
